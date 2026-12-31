import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
open private minN maxN c2 minC2_2 b2n pow2 bit pop3 pop5 and3 or3 diff3 sub3 and5 diff5 sub5 maskToForb disj10 edgeIdx
  degW freeDegW freeW12 maxIndepW minC2F dpA0E0 tbl4A0E0 okTri f0MinS8 col0MinS8 bestS8For exactF4S8 canon65List
  checkCanon65 DpA0E0Ok buW td0W tdMinW qdW uYW mfW minExRu canExtraV soloColMaskV minFree5 forcedAYc needYv
  extraTripleInfo extraTripleInfo3 EOpt UOpt buildEOpts capW maxAc1W tdEffW maxAc2W acMinW uHi0W okW pdTotW ruTotW
  checkPairV7 G1 G2 G3 G4 EOpt.mk EOpt.p EOpt.r EOpt.nw EOpt.uh EOpt.mf EOpt.ma EOpt.pt EOpt.rm EOpt.freeY EOpt.nv
  UOpt.u UOpt.uh
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
/-! Proof of H3.R1.H2.R1.H1.R1.H1: Subcase A0 with nY5 = 0 via SubA0E0Decide. -/
open private Point Block Space large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
  QuadCore.endpoints QuadCore.conflict
  QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
  QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
  QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private a1a0_Y5 a1a0_F4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
namespace E19H4Absorb7Pd9H3_H2_H1
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 E19H4Absorb7Pd9H3_H2 SubA0E0Decide
open scoped Classical
lemma sa0_c2_eq_choose (n : Nat) : c2 n = n.choose 2 := by
  unfold c2; rw [Nat.choose_two_right]
lemma sa0_sum_pd_even {M : S} : (∑ v : V, pd M v) % 2 = 0 := by
  have h : ∑ v : V, pd M v = 2 * (Pairs M).card := by
    have h1 : ∑ v : V, pd M v = ∑ e ∈ Pairs M, (e ∩ (univ : B)).card := by
      simpa [pd, pairDegree] using (sum_inter_incidence (Pairs M) id (univ : B)).symm
    rw [h1]
    calc ∑ e ∈ Pairs M, (e ∩ (univ : B)).card
        = ∑ _e ∈ Pairs M, 2 := sum_congr rfl fun e he => by rw [inter_univ]; exact pair2 he
      _ = 2 * (Pairs M).card := by simp [mul_comm]
  omega
lemma sa0_bit_mk5 (b0 b1 b2 b3 b4 : Bool) :
    let m := b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16
    m < 32 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 ∧ bit m 3 = b3 ∧ bit m 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
lemma sa0_bit_mk3 (b0 b1 b2 : Bool) :
    let m := b2n b0 + b2n b1 * 2 + b2n b2 * 4
    m < 8 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide
lemma sa0_bit_mk10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) :
    let m := b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16 +
             b2n b5 * 32 + b2n b6 * 64 + b2n b7 * 128 + b2n b8 * 256 + b2n b9 * 512
    m < 1024 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 ∧ bit m 3 = b3 ∧ bit m 4 = b4 ∧
    bit m 5 = b5 ∧ bit m 6 = b6 ∧ bit m 7 = b7 ∧ bit m 8 = b8 ∧ bit m 9 = b9 := by
  intro m
  have hb (b : Bool) : b2n b < 2 := by cases b <;> decide
  have hbe (b : Bool) : (b2n b == 1) = b := by cases b <;> decide
  have h0 := hb b0; have h1 := hb b1; have h2 := hb b2; have h3 := hb b3; have h4 := hb b4
  have h5 := hb b5; have h6 := hb b6; have h7 := hb b7; have h8 := hb b8; have h9 := hb b9
  have hm : b2n b0 + b2n b1 * 2 + b2n b2 * 4 + b2n b3 * 8 + b2n b4 * 16 +
      b2n b5 * 32 + b2n b6 * 64 + b2n b7 * 128 + b2n b8 * 256 + b2n b9 * 512 < 1024 := by omega
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (m / 1 % 2 == 1) = b0; rw [show m / 1 % 2 = b2n b0 by omega]; exact hbe b0
  · change (m / 2 % 2 == 1) = b1; rw [show m / 2 % 2 = b2n b1 by omega]; exact hbe b1
  · change (m / 4 % 2 == 1) = b2; rw [show m / 4 % 2 = b2n b2 by omega]; exact hbe b2
  · change (m / 8 % 2 == 1) = b3; rw [show m / 8 % 2 = b2n b3 by omega]; exact hbe b3
  · change (m / 16 % 2 == 1) = b4; rw [show m / 16 % 2 = b2n b4 by omega]; exact hbe b4
  · change (m / 32 % 2 == 1) = b5; rw [show m / 32 % 2 = b2n b5 by omega]; exact hbe b5
  · change (m / 64 % 2 == 1) = b6; rw [show m / 64 % 2 = b2n b6 by omega]; exact hbe b6
  · change (m / 128 % 2 == 1) = b7; rw [show m / 128 % 2 = b2n b7 by omega]; exact hbe b7
  · change (m / 256 % 2 == 1) = b8; rw [show m / 256 % 2 = b2n b8 by omega]; exact hbe b8
  · change (m / 512 % 2 == 1) = b9; rw [show m / 512 % 2 = b2n b9 by omega]; exact hbe b9
lemma sa0_d_bound_quad {L M : S} (hM : QuadCore L M) (v : V) :
    pd M v + 2 * td M v + (M.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 11 :=
  d_bound_quad hM v
lemma sa0_sum_fin5 (f : Fin 5 → Nat) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_five]
lemma sa0_sum_W {W : B} {ws : Fin 5 → V} (hinj : Function.Injective ws)
    (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (f : V → Nat) :
    ∑ w ∈ W, f w = f (ws 0) + f (ws 1) + f (ws 2) + f (ws 3) + f (ws 4) := by
  rw [hWeq,
      sum_insert (by simp [hinj.ne (by decide : (0 : Fin 5) ≠ 1), hinj.ne (by decide : (0 : Fin 5) ≠ 2),
        hinj.ne (by decide : (0 : Fin 5) ≠ 3), hinj.ne (by decide : (0 : Fin 5) ≠ 4)]),
      sum_insert (by simp [hinj.ne (by decide : (1 : Fin 5) ≠ 2), hinj.ne (by decide : (1 : Fin 5) ≠ 3),
        hinj.ne (by decide : (1 : Fin 5) ≠ 4)]),
      sum_insert (by simp [hinj.ne (by decide : (2 : Fin 5) ≠ 3), hinj.ne (by decide : (2 : Fin 5) ≠ 4)]),
      sum_insert (by simp [hinj.ne (by decide : (3 : Fin 5) ≠ 4)]), sum_singleton]
  omega
lemma sa0_filter_W {W : B} {ws : Fin 5 → V} (hinj : Function.Injective ws)
    (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (P : V → Prop) [DecidablePred P] :
    (W.filter P).card = b2n (decide (P (ws 0))) + b2n (decide (P (ws 1))) + b2n (decide (P (ws 2))) +
      b2n (decide (P (ws 3))) + b2n (decide (P (ws 4))) := by
  rw [card_eq_sum_ones, sum_filter, sa0_sum_W hinj hWeq]
  have h1 (p : Prop) [Decidable p] : (if p then 1 else 0) = b2n (decide p) := by by_cases hp : p <;> simp [b2n, hp]
  rw [h1, h1, h1, h1, h1]
lemma subA0_col_c2_and_s8 (hDp : DpA0E0Ok) {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {Y W : B} (hYcard : Y.card = 6) (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W)
    (hun_V : insert x Y ∪ W = univ)
    {col : I} (hcol_Y : ∀ y ∈ Y, col ∈ used c A y)
    (hcol_noAY : ∀ q ∈ A, q.2 = col → ¬ q.1 ⊆ Y)
    (hno_xY : ∀ y ∈ Y, ∀ q ∈ A, ¬ (x ∈ q.1 ∧ y ∈ q.1))
    (hcol_noTx : ∀ T ∈ cblk c col, x ∉ T.1)
    (hcol_k3 : csz c col ≤ 3) :
    let pWY := (A.filter fun q => q.2 = col ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card
    let sY := ∑ T ∈ cblk c col, (T.1 ∩ Y).card
    let cY := ∑ T ∈ cblk c col, (T.1 ∩ Y).card.choose 2
    sY = 6 - pWY ∧ pWY ≤ 5 ∧ 2 * pWY + 3 * csz c col ≤ 11 ∧
    minC2F (6 - pWY) (csz c col) (5 - pWY) ≤ cY := by
  intro pWY sY cY
  let QWY := A.filter fun q => q.2 = col ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty
  have hQWY_disj : ∀ q ∈ QWY, ∀ T ∈ cblk c col, Disjoint q.1 T.1 := fun q hq T hT =>
    ((hA.1 q (mem_filter.mp hq).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hq).2.1.symm)).symm
  have hQWY_card : ∀ q ∈ QWY, (q.1 ∩ Y).card = 1 ∧ (q.1 ∩ W).card = 1 := fun q hq => by
    obtain ⟨hqA, _, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hq
    obtain ⟨hwq, hwW⟩ := mem_inter.mp hw; obtain ⟨hyq, hyY⟩ := mem_inter.mp hy
    have hwy : w ≠ y := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ hwW)
    have hqeq : q.1 = {w, y} := by
      obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) hwq
      rw [hz, (show y = w ∨ y = z by simpa [hz] using hyq).resolve_left hwy.symm]
    have h1 : q.1 ∩ Y = {y} := by
      ext u; simp only [mem_inter, mem_singleton, hqeq, mem_insert]
      exact ⟨fun ⟨hu, huY⟩ => by rcases hu with rfl | rfl; exact (disjoint_left.mp hdisj_YW huY hwW).elim; rfl,
             fun hu => by subst hu; exact ⟨Or.inr rfl, hyY⟩⟩
    have h2 : q.1 ∩ W = {w} := by
      ext u; simp only [mem_inter, mem_singleton, hqeq, mem_insert]
      exact ⟨fun ⟨hu, huW⟩ => by rcases hu with rfl | rfl; rfl; exact (disjoint_left.mp hdisj_YW hyY huW).elim,
             fun hu => by subst hu; exact ⟨Or.inl rfl, hwW⟩⟩
    rw [h1, h2]; simp
  have hY_part : (∑ T ∈ cblk c col, (T.1 ∩ Y).card) + pWY = 6 := by
    let Y_T := Y.filter fun y => ∃ T ∈ cblk c col, y ∈ T.1
    let Y_P := Y.filter fun y => ∃ q ∈ QWY, y ∈ q.1
    have hdisj_TP : Disjoint Y_T Y_P := disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨_, T, hT, hyT⟩ := mem_filter.mp h1; obtain ⟨_, q, hq, hyq⟩ := mem_filter.mp h2
      exact disjoint_left.mp (hQWY_disj q hq T hT) hyq hyT
    have hun_TP : Y_T ∪ Y_P = Y := by
      ext y; simp only [mem_union, Y_T, Y_P, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hyY
        rcases mem_union.mp (hcol_Y y hyY) with ht | hpc
        · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp ht
          exact Or.inl ⟨hyY, T, mem_filter.mpr ⟨mem_attach _ _, hTc⟩, hyT⟩
        · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hpc
          obtain ⟨z, hzy, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) hyq
          have hz_notY : z ∉ Y := fun hzY => hcol_noAY q hqA hqc (by rw [hqeq]; intro u hu; rcases (show u = y ∨ u = z by simpa using hu) with rfl | rfl <;> assumption)
          have hzx : z ≠ x := fun hzx => hno_xY y hyY q hqA ⟨by simp [hqeq, hzx], hyq⟩
          have hzW : z ∈ W := by
            have := hun_V ▸ mem_univ z
            simp only [mem_union, mem_insert, hzx, hz_notY, false_or] at this; exact this
          exact Or.inr ⟨hyY, q, mem_filter.mpr ⟨hqA, hqc, ⟨z, mem_inter.mpr ⟨by simp [hqeq], hzW⟩⟩, ⟨y, mem_inter.mpr ⟨hyq, hyY⟩⟩⟩, hyq⟩
    have hYT_eq : Y_T.card = ∑ T ∈ cblk c col, (T.1 ∩ Y).card := by
      have hbi : Y_T = (cblk c col).biUnion fun T => T.1 ∩ Y := by
        ext y; simp only [Y_T, mem_filter, mem_biUnion, mem_inter]; exact ⟨fun ⟨hy, T, hT, hyT⟩ => ⟨T, hT, hyT, hy⟩, fun ⟨T, hT, hyT, hy⟩ => ⟨hy, T, hT, hyT⟩⟩
      rw [hbi, card_biUnion]
      intro a ha b hb hab; refine disjoint_left.mpr fun v hv1 hv2 => ?_
      exact hc a b hab ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv1).1, (mem_inter.mp hv2).1⟩⟩
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hYP_eq : Y_P.card = pWY := by
      have hbi : Y_P = QWY.biUnion fun q => q.1 ∩ Y := by
        ext y; simp only [Y_P, mem_filter, mem_biUnion, mem_inter]; exact ⟨fun ⟨hy, q, hq, hyq⟩ => ⟨q, hq, hyq, hy⟩, fun ⟨q, hq, hyq, hy⟩ => ⟨hy, q, hq, hyq⟩⟩
      rw [hbi, card_biUnion]
      · calc ∑ q ∈ QWY, (q.1 ∩ Y).card = ∑ _q ∈ QWY, 1 := sum_congr rfl fun q hq => (hQWY_card q hq).1
          _ = pWY := by simp [pWY, QWY]
      · intro a ha b hb hab; refine disjoint_left.mpr fun v hv1 hv2 => ?_
        exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab).2
          ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm)) (mem_inter.mp hv1).1 (mem_inter.mp hv2).1
    have hc := card_union_of_disjoint hdisj_TP
    rw [hun_TP, hYcard, hYT_eq, hYP_eq] at hc; exact hc.symm
  have hW_disj_le5 : (∑ T ∈ cblk c col, (T.1 ∩ W).card) + pWY ≤ 5 := by
    let W_T := (cblk c col).biUnion fun T => T.1 ∩ W
    let W_P := QWY.biUnion fun q => q.1 ∩ W
    have hdisj : Disjoint W_T W_P := disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨T, hT, hwT⟩ := mem_biUnion.mp h1; obtain ⟨q, hq, hwq⟩ := mem_biUnion.mp h2
      exact disjoint_left.mp (hQWY_disj q hq T hT) (mem_inter.mp hwq).1 (mem_inter.mp hwT).1
    have hsub : W_T ∪ W_P ⊆ W := union_subset (biUnion_subset.mpr fun _ _ => inter_subset_right) (biUnion_subset.mpr fun _ _ => inter_subset_right)
    have hW5 : W.card = 5 := by
      have := sa0_filter_W hws_inj hWeq (fun _ => True)
      simpa [b2n] using this
    have hWT : W_T.card = ∑ T ∈ cblk c col, (T.1 ∩ W).card := card_biUnion fun a ha b hb hab =>
      disjoint_left.mpr fun v h1 h2 => hc a b hab ⟨v, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hWP : W_P.card = pWY := by
      rw [card_biUnion]
      · calc ∑ q ∈ QWY, (q.1 ∩ W).card = ∑ _q ∈ QWY, 1 := sum_congr rfl fun q hq => (hQWY_card q hq).2
          _ = pWY := by simp [pWY, QWY]
      · intro a ha b hb hab; exact disjoint_left.mpr fun v h1 h2 =>
          disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab).2
            ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm)) (mem_inter.mp h1).1 (mem_inter.mp h2).1
    have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, hWT, hWP, hW5] at hle; exact hle
  have hT_split : ∀ T ∈ cblk c col, (T.1 ∩ Y).card + (T.1 ∩ W).card = T.1.card ∧ 3 ≤ T.1.card ∧ T.1.card ≤ 4 := by
    intro T hT
    have hdisj : Disjoint (T.1 ∩ Y) (T.1 ∩ W) := disjoint_left.mpr fun v h1 h2 =>
      disjoint_left.mp hdisj_YW (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have hun : (T.1 ∩ Y) ∪ (T.1 ∩ W) = T.1 := by
      ext v; simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hvT
        have hvx : v ≠ x := fun h => hcol_noTx T hT (h ▸ hvT)
        have := hun_V ▸ mem_univ v; simp only [mem_union, mem_insert, hvx, false_or] at this
        rcases this with hvY | hvW
        · exact Or.inl ⟨hvT, hvY⟩
        · exact Or.inr ⟨hvT, hvW⟩
    have hc' := card_union_of_disjoint hdisj; rw [hun] at hc'
    exact ⟨hc'.symm, (mem_filter.mp T.2).2, QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)⟩
  have hk_ge1 : 1 ≤ csz c col := hpos col
  have h3k_le : 3 * csz c col ≤ sY + ∑ T ∈ cblk c col, (T.1 ∩ W).card := by
    calc 3 * csz c col = ∑ _T ∈ cblk c col, 3 := by simp [csz, mul_comm]
      _ ≤ ∑ T ∈ cblk c col, ((T.1 ∩ Y).card + (T.1 ∩ W).card) := sum_le_sum fun T hT => by have := hT_split T hT; omega
      _ = sY + ∑ T ∈ cblk c col, (T.1 ∩ W).card := sum_add_distrib
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hmin : minC2F sY (csz c col) (5 - pWY) ≤ cY := by
    have h3 : csz c col = 1 ∨ csz c col = 2 ∨ csz c col = 3 := by omega
    rcases h3 with hk1 | hk2 | hk3
    · obtain ⟨T1, hT1⟩ := card_eq_one.mp hk1
      have h1 := hT_split T1 (hT1 ▸ mem_singleton_self T1)
      have hT1_W : (T1.1 ∩ W).card ≤ 5 - pWY := by rw [hT1, sum_singleton] at hW_disj_le5; omega
      have hsY_eq : sY = (T1.1 ∩ Y).card := by dsimp only [sY]; rw [hT1, sum_singleton]
      have hcY_eq : cY = c2 (T1.1 ∩ Y).card := by dsimp only [cY]; rw [hT1, sum_singleton, sa0_c2_eq_choose]
      rw [hk1, hsY_eq, hcY_eq]; exact minC2F_sound_1 hDp (by omega) (by omega) (by omega)
    · obtain ⟨T1, T2, hne, hT12⟩ := card_eq_two.mp hk2
      have h1 := hT_split T1 (hT12 ▸ mem_insert_self _ _)
      have h2 := hT_split T2 (hT12 ▸ mem_insert_of_mem (mem_singleton_self _))
      have hTW : (T1.1 ∩ W).card + (T2.1 ∩ W).card ≤ 5 - pWY := by rw [hT12, sum_pair hne] at hW_disj_le5; omega
      have hsY_eq : sY = (T1.1 ∩ Y).card + (T2.1 ∩ Y).card := by dsimp only [sY]; rw [hT12, sum_pair hne]
      have hcY_eq : cY = c2 (T1.1 ∩ Y).card + c2 (T2.1 ∩ Y).card := by
        dsimp only [cY]; rw [hT12, sum_pair hne, sa0_c2_eq_choose, sa0_c2_eq_choose]
      rw [hk2, hsY_eq, hcY_eq]; exact minC2F_sound_2 hDp (by omega) (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨T1, T2, T3, h12, h13, h23, hT123⟩ := card_eq_three.mp hk3
      have h1 := hT_split T1 (hT123 ▸ mem_insert_self _ _)
      have h2 := hT_split T2 (hT123 ▸ mem_insert_of_mem (mem_insert_self _ _))
      have h3 := hT_split T3 (hT123 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      have hTW : (T1.1 ∩ W).card + (T2.1 ∩ W).card + (T3.1 ∩ W).card ≤ 5 - pWY := by
        rw [hT123, sum_insert (by simp [h12, h13]), sum_pair h23] at hW_disj_le5; omega
      have hsY_eq : sY = (T1.1 ∩ Y).card + (T2.1 ∩ Y).card + (T3.1 ∩ Y).card := by
        dsimp only [sY]; rw [hT123, sum_insert (by simp [h12, h13]), sum_pair h23]; omega
      have hcY_eq : cY = c2 (T1.1 ∩ Y).card + c2 (T2.1 ∩ Y).card + c2 (T3.1 ∩ Y).card := by
        dsimp only [cY]; rw [hT123, sum_insert (by simp [h12, h13]), sum_pair h23,
          sa0_c2_eq_choose, sa0_c2_eq_choose, sa0_c2_eq_choose]; omega
      rw [hk3, hsY_eq, hcY_eq]; exact minC2F_sound_3 hDp (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rwa [show sY = 6 - pWY by omega] at hmin
lemma subA0_col_f0MinS8 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {Y W : B} (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hun_V : insert x Y ∪ W = univ)
    {col : I} (hcol_noTx : ∀ T ∈ cblk c col, x ∉ T.1) (hcol_k3 : csz c col ≤ 3)
    {f12 a034 aF rem034 : Nat}
    (hf12 : f12 = 1 → ∀ T ∈ cblk c col, (T.1 ∩ ({ws 1, ws 2} : B)).card ≤ 1)
    (ha034 : ∀ T ∈ cblk c col, (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card ≤ a034)
    (haF : ∀ T ∈ cblk c col, (T.1 ∩ W).card ≤ aF)
    (hrem034 : ∑ T ∈ cblk c col, (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card ≤ rem034) :
    let S8 := Y ∪ {ws 1, ws 2}
    let sY := ∑ T ∈ cblk c col, (T.1 ∩ Y).card
    let sB := ∑ T ∈ cblk c col, (T.1 ∩ ({ws 1, ws 2} : B)).card
    let cY := ∑ T ∈ cblk c col, (T.1 ∩ Y).card.choose 2
    let cS8 := ∑ T ∈ cblk c col, (T.1 ∩ S8).card.choose 2
    f0MinS8 sY sB rem034 (csz c col) f12 a034 aF cY ≤ cS8 := by
  intro S8 sY sB cY cS8
  have h12_sub : ({ws 1, ws 2} : B) ⊆ W := by
    rw [hWeq]; intro u hu; simp only [mem_insert, mem_singleton] at hu ⊢
    rcases hu with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have h034_sub : ({ws 0, ws 3, ws 4} : B) ⊆ W := by
    rw [hWeq]; intro u hu; simp only [mem_insert, mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hdisj_12_034 : Disjoint ({ws 1, ws 2} : B) ({ws 0, ws 3, ws 4} : B) := disjoint_left.mpr fun u h1 h2 => by
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h
    · exact hws_inj.ne (by decide : (1 : Fin 5) ≠ 0) h
    · exact hws_inj.ne (by decide : (1 : Fin 5) ≠ 3) h
    · exact hws_inj.ne (by decide : (1 : Fin 5) ≠ 4) h
    · exact hws_inj.ne (by decide : (2 : Fin 5) ≠ 0) h
    · exact hws_inj.ne (by decide : (2 : Fin 5) ≠ 3) h
    · exact hws_inj.ne (by decide : (2 : Fin 5) ≠ 4) h
  have hun_W : ({ws 1, ws 2} : B) ∪ ({ws 0, ws 3, ws 4} : B) = W := by
    rw [hWeq]; ext u; simp only [mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl | rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have htri : ∀ T ∈ cblk c col,
      let s := (T.1 ∩ Y).card
      let b := (T.1 ∩ ({ws 1, ws 2} : B)).card
      let w := (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card
      okTri (if f12 == 1 then 1 else 2) a034 aF s b = true ∧
      3 - (s + b) ≤ w ∧
      (T.1 ∩ S8).card = s + b := by
    intro T hT s b w
    have hW_eq : (T.1 ∩ W).card = b + w := by
      have hd : Disjoint (T.1 ∩ ({ws 1, ws 2} : B)) (T.1 ∩ ({ws 0, ws 3, ws 4} : B)) :=
        disjoint_left.mpr fun u h1 h2 => disjoint_left.mp hdisj_12_034 (mem_inter.mp h1).2 (mem_inter.mp h2).2
      rw [← card_union_of_disjoint hd, ← inter_union_distrib_left, hun_W]
    have hT_eq : s + (T.1 ∩ W).card = T.1.card := by
      have hd : Disjoint (T.1 ∩ Y) (T.1 ∩ W) := disjoint_left.mpr fun u h1 h2 => disjoint_left.mp hdisj_YW (mem_inter.mp h1).2 (mem_inter.mp h2).2
      have hu : (T.1 ∩ Y) ∪ (T.1 ∩ W) = T.1 := by
        ext u; simp only [mem_union, mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro huT; have hux : u ≠ x := fun h => hcol_noTx T hT (h ▸ huT)
          have := hun_V ▸ mem_univ u; simp only [mem_union, mem_insert, hux, false_or] at this
          rcases this with hY | hW
          · exact Or.inl ⟨huT, hY⟩
          · exact Or.inr ⟨huT, hW⟩
      rw [← card_union_of_disjoint hd, hu]
    have hS8_eq : (T.1 ∩ S8).card = s + b := by
      have hd : Disjoint (T.1 ∩ Y) (T.1 ∩ ({ws 1, ws 2} : B)) :=
        disjoint_left.mpr fun u h1 h2 => disjoint_left.mp hdisj_YW (mem_inter.mp h1).2 (h12_sub (mem_inter.mp h2).2)
      rw [← card_union_of_disjoint hd, ← inter_union_distrib_left]
    have h3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
    have h4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
    have hb2 : b ≤ (if f12 == 1 then 1 else 2) := by
      split_ifs with hf
      · exact hf12 (beq_iff_eq.mp hf) T hT
      · exact (card_le_card inter_subset_right).trans card_le_two
    have hw_a := ha034 T hT
    have hbw_a := haF T hT
    refine ⟨?_, by omega, hS8_eq⟩
    unfold okTri; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨by omega, hb2⟩, by omega⟩, by omega⟩, by omega⟩
  have hk_ge1 : 1 ≤ csz c col := hpos col
  have h3 : csz c col = 1 ∨ csz c col = 2 ∨ csz c col = 3 := by omega
  rcases h3 with hk1 | hk2 | hk3
  · obtain ⟨T1, hT1⟩ := card_eq_one.mp hk1
    have h1 := htri T1 (hT1 ▸ mem_singleton_self T1)
    have hsY : sY = (T1.1 ∩ Y).card := by dsimp only [sY]; rw [hT1, sum_singleton]
    have hsB : sB = (T1.1 ∩ ({ws 1, ws 2} : B)).card := by dsimp only [sB]; rw [hT1, sum_singleton]
    have hcY : cY = c2 (T1.1 ∩ Y).card := by dsimp only [cY]; rw [hT1, sum_singleton, sa0_c2_eq_choose]
    have hcS8 : cS8 = c2 ((T1.1 ∩ Y).card + (T1.1 ∩ ({ws 1, ws 2} : B)).card) := by
      dsimp only [cS8]; rw [hT1, sum_singleton, h1.2.2, sa0_c2_eq_choose]
    have hw : 3 - ((T1.1 ∩ Y).card + (T1.1 ∩ ({ws 1, ws 2} : B)).card) ≤ rem034 := by
      rw [hT1, sum_singleton] at hrem034; exact h1.2.1.trans hrem034
    rw [hk1, hsY, hsB, hcS8]; exact f0MinS8_sound_1 h1.1 hw hcY.symm
  · obtain ⟨T1, T2, hne, hT12⟩ := card_eq_two.mp hk2
    have h1 := htri T1 (hT12 ▸ mem_insert_self _ _)
    have h2 := htri T2 (hT12 ▸ mem_insert_of_mem (mem_singleton_self _))
    have hsY : (T1.1 ∩ Y).card + (T2.1 ∩ Y).card = sY := by dsimp only [sY]; rw [hT12, sum_pair hne]
    have hsB : (T1.1 ∩ ({ws 1, ws 2} : B)).card + (T2.1 ∩ ({ws 1, ws 2} : B)).card = sB := by dsimp only [sB]; rw [hT12, sum_pair hne]
    have hcY : c2 (T1.1 ∩ Y).card + c2 (T2.1 ∩ Y).card = cY := by dsimp only [cY]; rw [hT12, sum_pair hne, sa0_c2_eq_choose, sa0_c2_eq_choose]
    have hcS8 : cS8 = c2 ((T1.1 ∩ Y).card + (T1.1 ∩ ({ws 1, ws 2} : B)).card) + c2 ((T2.1 ∩ Y).card + (T2.1 ∩ ({ws 1, ws 2} : B)).card) := by
      dsimp only [cS8]; rw [hT12, sum_pair hne, h1.2.2, h2.2.2, sa0_c2_eq_choose, sa0_c2_eq_choose]
    have hw : (3 - ((T1.1 ∩ Y).card + (T1.1 ∩ ({ws 1, ws 2} : B)).card)) + (3 - ((T2.1 ∩ Y).card + (T2.1 ∩ ({ws 1, ws 2} : B)).card)) ≤ rem034 := by
      rw [hT12, sum_pair hne] at hrem034; exact (Nat.add_le_add h1.2.1 h2.2.1).trans hrem034
    rw [hk2, hcS8]; exact f0MinS8_sound_2 hsY hsB h1.1 h2.1 hw hcY
  · obtain ⟨T1, T2, T3, h12, h13, h23, hT123⟩ := card_eq_three.mp hk3
    have h1 := htri T1 (hT123 ▸ mem_insert_self _ _)
    have h2 := htri T2 (hT123 ▸ mem_insert_of_mem (mem_insert_self _ _))
    have h3 := htri T3 (hT123 ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hsY : (T1.1 ∩ Y).card + (T2.1 ∩ Y).card + (T3.1 ∩ Y).card = sY := by
      dsimp only [sY]; rw [hT123, sum_insert (by simp [h12, h13]), sum_pair h23]; omega
    have hsB : (T1.1 ∩ ({ws 1, ws 2} : B)).card + (T2.1 ∩ ({ws 1, ws 2} : B)).card + (T3.1 ∩ ({ws 1, ws 2} : B)).card = sB := by
      dsimp only [sB]; rw [hT123, sum_insert (by simp [h12, h13]), sum_pair h23]; omega
    have hcY : c2 (T1.1 ∩ Y).card + c2 (T2.1 ∩ Y).card + c2 (T3.1 ∩ Y).card = cY := by
      dsimp only [cY]; rw [hT123, sum_insert (by simp [h12, h13]), sum_pair h23,
        sa0_c2_eq_choose, sa0_c2_eq_choose, sa0_c2_eq_choose]; omega
    have hcS8 : cS8 = c2 ((T1.1 ∩ Y).card + (T1.1 ∩ ({ws 1, ws 2} : B)).card) +
        c2 ((T2.1 ∩ Y).card + (T2.1 ∩ ({ws 1, ws 2} : B)).card) +
        c2 ((T3.1 ∩ Y).card + (T3.1 ∩ ({ws 1, ws 2} : B)).card) := by
      dsimp only [cS8]; rw [hT123, sum_insert (by simp [h12, h13]), sum_pair h23,
        h1.2.2, h2.2.2, h3.2.2, sa0_c2_eq_choose, sa0_c2_eq_choose, sa0_c2_eq_choose]; omega
    have hw : (3 - ((T1.1 ∩ Y).card + (T1.1 ∩ ({ws 1, ws 2} : B)).card)) +
        (3 - ((T2.1 ∩ Y).card + (T2.1 ∩ ({ws 1, ws 2} : B)).card)) +
        (3 - ((T3.1 ∩ Y).card + (T3.1 ∩ ({ws 1, ws 2} : B)).card)) ≤ rem034 := by
      rw [hT123, sum_insert (by simp [h12, h13]), sum_pair h23] at hrem034
      have := h1.2.1; have := h2.2.1; have := h3.2.1; omega
    rw [hk3, hcS8]; exact f0MinS8_sound_3 hsY hsB h1.1 h2.1 h3.1 hw hcY
lemma subA0_tbl4_bound (hDp : DpA0E0Ok) {mc mp P R Rmax : Nat}
    {p0 p1 p2 p3 k0 k1 k2 k3 c0 c1 c2v c3 : Nat}
    (hmc : mc = 2 ∨ mc = 3) (hmp : mp ≤ 5) (hP : P ≤ 18) (hR : R ≤ Rmax) (hRm : Rmax ≤ 10)
    (hpSum : p0 + p1 + p2 + p3 = P) (hkSum : k0 + k1 + k2 + k3 = R)
    (hp0 : p0 ≤ mp) (hp1 : p1 ≤ mp) (hp2 : p2 ≤ mp) (hp3 : p3 ≤ mp)
    (hk0 : 1 ≤ k0 ∧ k0 ≤ mc ∧ 2 * p0 + 3 * k0 ≤ 11)
    (hk1 : 1 ≤ k1 ∧ k1 ≤ mc ∧ 2 * p1 + 3 * k1 ≤ 11)
    (hk2 : 1 ≤ k2 ∧ k2 ≤ mc ∧ 2 * p2 + 3 * k2 ≤ 11)
    (hk3 : 1 ≤ k3 ∧ k3 ≤ mc ∧ 2 * p3 + 3 * k3 ≤ 11)
    (hc0 : minC2F (6 - p0) k0 (5 - p0) ≤ c0) (hc1 : minC2F (6 - p1) k1 (5 - p1) ≤ c1)
    (hc2 : minC2F (6 - p2) k2 (5 - p2) ≤ c2v) (hc3 : minC2F (6 - p3) k3 (5 - p3) ≤ c3) :
    tbl4A0E0 mc mp P Rmax ≤ c0 + c1 + c2v + c3 := by
  have h00 : dpA0E0 mc mp 0 0 0 = 0 := by rcases hmc with rfl | rfl <;> interval_cases mp <;> decide
  have s1 : dpA0E0 mc mp 1 p0 k0 ≤ c0 := by
    have h := dpA0E0_step hDp hmc hmp (by decide : 0 < 4) (by omega : 0 + p0 ≤ 18) (by omega : 0 + k0 ≤ 10)
      hp0 hk0.1 hk0.2.1 hk0.2.2
    rw [Nat.zero_add, Nat.zero_add, h00, Nat.zero_add] at h; omega
  have s2 : dpA0E0 mc mp 2 (p0 + p1) (k0 + k1) ≤ c0 + c1 := by
    have h := dpA0E0_step hDp hmc hmp (by decide : 1 < 4) (by omega : p0 + p1 ≤ 18) (by omega : k0 + k1 ≤ 10)
      hp1 hk1.1 hk1.2.1 hk1.2.2
    exact h.trans (Nat.add_le_add s1 hc1)
  have s3 : dpA0E0 mc mp 3 (p0 + p1 + p2) (k0 + k1 + k2) ≤ c0 + c1 + c2v := by
    have h := dpA0E0_step hDp hmc hmp (by decide : 2 < 4) (by omega : p0 + p1 + p2 ≤ 18) (by omega : k0 + k1 + k2 ≤ 10)
      hp2 hk2.1 hk2.2.1 hk2.2.2
    exact h.trans (Nat.add_le_add s2 hc2)
  have s4 : dpA0E0 mc mp 4 P R ≤ c0 + c1 + c2v + c3 := by
    have h := dpA0E0_step hDp hmc hmp (by decide : 3 < 4) (by omega : p0 + p1 + p2 + p3 ≤ 18) (by omega : k0 + k1 + k2 + k3 ≤ 10)
      hp3 hk3.1 hk3.2.1 hk3.2.2
    rw [hpSum, hkSum] at h
    exact h.trans (Nat.add_le_add s3 hc3)
  exact (tbl4A0E0_le_dp hDp hmc hmp hP hR hRm).trans s4
lemma subA0_f0_s8_bound (hDp : DpA0E0Ok) {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {Y W : B} (hYcard : Y.card = 6) (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {col : I} (hcol_notx : col ∉ used c A x)
    (hcol_Y : ∀ y ∈ Y, col ∈ used c A y)
    (hcol_w1 : col ∈ used c A (ws 1)) (hcol_w2 : col ∈ used c A (ws 2))
    (hcol_noAY : ∀ q ∈ A, q.2 = col → ¬ q.1 ⊆ Y)
    (hno_xY : ∀ y ∈ Y, ∀ q ∈ A, ¬ (x ∈ q.1 ∧ y ∈ q.1))
    (hcol_k3 : csz c col ≤ 3)
    {wT12 wT034 f12 a034 aF rWMax maxS8 : Nat}
    (hf12 : f12 = 1 → (∀ T ∈ cblk c col, (T.1 ∩ ({ws 1, ws 2} : B)).card ≤ 1) ∧ (({ws 1, ws 2} : B), col) ∉ A)
    (hf12_01 : f12 = 0 ∨ f12 = 1)
    (ha034 : ∀ T ∈ cblk c col, (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card ≤ a034)
    (haF : ∀ T ∈ cblk c col, (T.1 ∩ W).card ≤ aF)
    (hWT12_le : ∑ T ∈ cblk c col, (T.1 ∩ ({ws 1, ws 2} : B)).card ≤ wT12)
    (hWT034_le : ∑ T ∈ cblk c col, (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card ≤ wT034)
    (hrW_le : (A.filter fun q => q.2 = col ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).card ≤ rWMax)
    (hS8_le : (∑ T ∈ cblk c col, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) +
              (if (({ws 1, ws 2} : B), col) ∈ A then 1 else 0) ≤ maxS8)
    (hS8_lt50 : maxS8 < 50) :
    let QWY12 := A.filter fun q => q.2 = col ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty
    let QWY034 := A.filter fun q => q.2 = col ∧ (q.1 ∩ ({ws 0, ws 3, ws 4} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty
    let QRW := A.filter fun q => q.2 = col ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty
    let rem12 := ∑ T ∈ cblk c col, (T.1 ∩ ({ws 1, ws 2} : B)).card
    let cY := ∑ T ∈ cblk c col, (T.1 ∩ Y).card.choose 2
    let cS8 := (∑ T ∈ cblk c col, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) +
               (if (({ws 1, ws 2} : B), col) ∈ A then 1 else 0)
    QWY12.card + QWY034.card = (A.filter fun q => q.2 = col ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ∧
    QRW.card ≤ 2 ∧ rem12 ≤ 2 ∧
    bestS8For wT12 wT034 f12 a034 aF rWMax maxS8 QWY12.card QWY034.card (csz c col) QRW.card rem12 cY ≤ cS8 := by
  intro QWY12 QWY034 QRW rem12 cY cS8
  have h12_sub : ({ws 1, ws 2} : B) ⊆ W := by
    rw [hWeq]; intro u hu; simp only [mem_insert, mem_singleton] at hu ⊢
    rcases hu with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have h034_sub : ({ws 0, ws 3, ws 4} : B) ⊆ W := by
    rw [hWeq]; intro u hu; simp only [mem_insert, mem_singleton] at hu ⊢
    rcases hu with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hdisj_12_034 : Disjoint ({ws 1, ws 2} : B) ({ws 0, ws 3, ws 4} : B) := disjoint_left.mpr fun u h1 h2 => by
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h | h
    · exact hws_inj.ne (by decide : (1 : Fin 5) ≠ 0) h
    · exact hws_inj.ne (by decide : (1 : Fin 5) ≠ 3) h
    · exact hws_inj.ne (by decide : (1 : Fin 5) ≠ 4) h
    · exact hws_inj.ne (by decide : (2 : Fin 5) ≠ 0) h
    · exact hws_inj.ne (by decide : (2 : Fin 5) ≠ 3) h
    · exact hws_inj.ne (by decide : (2 : Fin 5) ≠ 4) h
  have hun_W : ({ws 1, ws 2} : B) ∪ ({ws 0, ws 3, ws 4} : B) = W := by
    rw [hWeq]; ext u; simp only [mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl | rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have hnoTx : ∀ T ∈ cblk c col, x ∉ T.1 := fun T hT hxT => hcol_notx (mem_union_left _ (mem_tc.mpr ⟨T, hxT, (mem_filter.mp hT).2⟩))
  have hnoAx : ∀ q ∈ A, q.2 = col → x ∉ q.1 := fun q hq hqc hxq => hcol_notx (mem_union_right _ (mem_pc.mpr ⟨q, hq, hxq, hqc⟩))
  have hcol_base := subA0_col_c2_and_s8 hDp hL hM hc hpos hA hws_inj hYcard hWeq hdisj_YW hxY hxW hun_V hcol_Y hcol_noAY hno_xY hnoTx hcol_k3
  have hdisj_Q : Disjoint QWY12 QWY034 := disjoint_left.mpr fun q h1 h2 => by
    obtain ⟨hqA, _, ⟨a, ha⟩, ⟨y, hy⟩⟩ := mem_filter.mp h1
    obtain ⟨_, _, ⟨b, hb⟩, _⟩ := mem_filter.mp h2
    obtain ⟨haq, ha12⟩ := mem_inter.mp ha; obtain ⟨hbq, hb034⟩ := mem_inter.mp hb; obtain ⟨hyq, hyY⟩ := mem_inter.mp hy
    have hab : a ≠ b := fun h => disjoint_left.mp hdisj_12_034 ha12 (h ▸ hb034)
    have hay : a ≠ y := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ h12_sub ha12)
    have hby : b ≠ y := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ h034_sub hb034)
    have hsub3 : ({a, b, y} : B) ⊆ q.1 := fun u hu => by rcases (show u = a ∨ u = b ∨ u = y by simpa using hu) with rfl | rfl | rfl <;> assumption
    have hc3 : 3 ≤ q.1.card := by
      have := card_le_card hsub3
      rw [card_insert_of_notMem (by simp [hab, hay]), card_pair hby] at this; exact this
    have := pair2 (hA.1 q hqA).1; omega
  have hun_Q : QWY12 ∪ QWY034 = A.filter fun q => q.2 = col ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty := by
    ext q; simp only [mem_union, QWY12, QWY034, mem_filter]
    constructor
    · rintro (⟨h1, h2, ⟨a, ha⟩, h4⟩ | ⟨h1, h2, ⟨a, ha⟩, h4⟩)
      · exact ⟨h1, h2, ⟨a, mem_inter.mpr ⟨(mem_inter.mp ha).1, h12_sub (mem_inter.mp ha).2⟩⟩, h4⟩
      · exact ⟨h1, h2, ⟨a, mem_inter.mpr ⟨(mem_inter.mp ha).1, h034_sub (mem_inter.mp ha).2⟩⟩, h4⟩
    · rintro ⟨h1, h2, ⟨a, ha⟩, h4⟩
      obtain ⟨haq, haW⟩ := mem_inter.mp ha
      rcases mem_union.mp (hun_W ▸ haW) with ha12 | ha034
      · exact Or.inl ⟨h1, h2, ⟨a, mem_inter.mpr ⟨haq, ha12⟩⟩, h4⟩
      · exact Or.inr ⟨h1, h2, ⟨a, mem_inter.mpr ⟨haq, ha034⟩⟩, h4⟩
  have hQ_sum : QWY12.card + QWY034.card = (A.filter fun q => q.2 = col ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card := by
    rw [← card_union_of_disjoint hdisj_Q, hun_Q]
  let B12 : B := {ws 1, ws 2}
  let B034 : B := {ws 0, ws 3, ws 4}
  have hB12_2 : B12.card = 2 := card_pair (hws_inj.ne (by decide : (1 : Fin 5) ≠ 2))
  have hB034_3 : B034.card = 3 := by
    rw [card_insert_of_notMem (by simp [hws_inj.ne (by decide : (0 : Fin 5) ≠ 3), hws_inj.ne (by decide : (0 : Fin 5) ≠ 4)]),
        card_pair (hws_inj.ne (by decide : (3 : Fin 5) ≠ 4))]
  let d12 := ∑ q ∈ QRW, (q.1 ∩ B12).card
  let d034 := ∑ q ∈ QRW, (q.1 ∩ B034).card
  have hcov12 : QWY12.card + d12 + rem12 = 2 := by
    let S_WY := QWY12.biUnion fun q => q.1 ∩ B12
    let S_RW := QRW.biUnion fun q => q.1 ∩ B12
    let S_T := (cblk c col).biUnion fun T => T.1 ∩ B12
    have hq_disj : ∀ a ∈ A, a.2 = col → ∀ b ∈ A, b.2 = col → a ≠ b → Disjoint a.1 b.1 := fun a ha hac b hb hbc hne =>
      (hA.2 a ha b hb hne).2 (hac.trans hbc.symm)
    have hWY_c : S_WY.card = QWY12.card := by
      rw [card_biUnion]
      · calc ∑ q ∈ QWY12, (q.1 ∩ B12).card = ∑ _q ∈ QWY12, 1 := sum_congr rfl fun q hq => by
              obtain ⟨hqA, _, ⟨a, ha⟩, ⟨y, hy⟩⟩ := mem_filter.mp hq
              obtain ⟨haq, ha12⟩ := mem_inter.mp ha; obtain ⟨hyq, hyY⟩ := mem_inter.mp hy
              have hay : a ≠ y := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ h12_sub ha12)
              obtain ⟨z, _, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) haq
              have hzy : y = z := (show y = a ∨ y = z by simpa [hqeq] using hyq).resolve_left hay.symm
              have heq1 : q.1 ∩ B12 = {a} := by
                ext u; simp only [mem_inter, mem_singleton, hqeq, ← hzy, mem_insert]
                exact ⟨fun ⟨hu, hu12⟩ => by rcases hu with rfl | rfl; rfl; exact (disjoint_left.mp hdisj_YW hyY (h12_sub hu12)).elim,
                       fun hu => by subst hu; exact ⟨Or.inl rfl, ha12⟩⟩
              rw [heq1, card_singleton]
          _ = QWY12.card := by simp
      · intro a ha b hb hab; exact disjoint_left.mpr fun v h1 h2 =>
          disjoint_left.mp (hq_disj a (mem_filter.mp ha).1 (mem_filter.mp ha).2.1 b (mem_filter.mp hb).1 (mem_filter.mp hb).2.1 hab)
            (mem_inter.mp h1).1 (mem_inter.mp h2).1
    have hRW_c : S_RW.card = d12 := card_biUnion fun a ha b hb hab =>
      disjoint_left.mpr fun v h1 h2 =>
        disjoint_left.mp (hq_disj a (mem_filter.mp ha).1 (mem_filter.mp ha).2.1 b (mem_filter.mp hb).1 (mem_filter.mp hb).2.1 hab)
          (mem_inter.mp h1).1 (mem_inter.mp h2).1
    have hT_c : S_T.card = rem12 := card_biUnion fun a ha b hb hab =>
      disjoint_left.mpr fun v h1 h2 => hc a b hab ⟨v, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hd1 : Disjoint S_WY S_RW := disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨a, ha, hva⟩ := mem_biUnion.mp h1; obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp h2
      have hne : a ≠ b := fun h => by
        subst h; obtain ⟨_, _, _, ⟨y, hy⟩⟩ := mem_filter.mp ha
        exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 ((mem_filter.mp hb).2.2.1 (mem_inter.mp hy).1)
      exact disjoint_left.mp (hq_disj a (mem_filter.mp ha).1 (mem_filter.mp ha).2.1 b (mem_filter.mp hb).1 (mem_filter.mp hb).2.1 hne)
        (mem_inter.mp hva).1 (mem_inter.mp hvb).1
    have hd2 : Disjoint (S_WY ∪ S_RW) S_T := disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp h2
      rcases mem_union.mp h1 with h | h
      · obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp h
        exact disjoint_left.mp (((hA.1 q (mem_filter.mp hq).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hq).2.1.symm)).symm)
          (mem_inter.mp hvq).1 (mem_inter.mp hvT).1
      · obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp h
        exact disjoint_left.mp (((hA.1 q (mem_filter.mp hq).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hq).2.1.symm)).symm)
          (mem_inter.mp hvq).1 (mem_inter.mp hvT).1
    have hun12 : S_WY ∪ S_RW ∪ S_T = B12 := by
      ext u; simp only [mem_union, S_WY, S_RW, S_T, mem_biUnion, mem_inter]
      constructor
      · rintro ((⟨_, _, _, h⟩ | ⟨_, _, _, h⟩) | ⟨_, _, _, h⟩) <;> exact h
      · intro hu12
        have hcol_u : col ∈ used c A u := by
          rcases (show u = ws 1 ∨ u = ws 2 by simpa [B12] using hu12) with rfl | rfl; exact hcol_w1; exact hcol_w2
        rcases mem_union.mp hcol_u with ht | hpc
        · obtain ⟨T, huT, hTc⟩ := mem_tc.mp ht
          exact Or.inr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTc⟩, huT, hu12⟩
        · obtain ⟨q, hqA, huq, hqc⟩ := mem_pc.mp hpc
          obtain ⟨z, _, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) huq
          have hzx : z ≠ x := fun h => hnoAx q hqA hqc (by simp [hqeq, h])
          have hz_un := hun_V ▸ mem_univ z; simp only [mem_union, mem_insert, hzx, false_or] at hz_un
          rcases hz_un with hzY | hzW
          · exact Or.inl (Or.inl ⟨q, mem_filter.mpr ⟨hqA, hqc, ⟨u, mem_inter.mpr ⟨huq, hu12⟩⟩, ⟨z, mem_inter.mpr ⟨by simp [hqeq], hzY⟩⟩⟩, huq, hu12⟩)
          · exact Or.inl (Or.inr ⟨q, mem_filter.mpr ⟨hqA, hqc, by rw [hqeq]; intro v hv; rcases (show v = u ∨ v = z by simpa using hv) with rfl | rfl; exact h12_sub hu12; exact hzW, ⟨u, mem_inter.mpr ⟨huq, hu12⟩⟩⟩, huq, hu12⟩)
    have hc' := card_union_of_disjoint hd2; rw [card_union_of_disjoint hd1, hun12, hB12_2, hWY_c, hRW_c, hT_c] at hc'
    exact hc'.symm
  have hcov034 : QWY034.card + d034 + (∑ T ∈ cblk c col, (T.1 ∩ B034).card) ≤ 3 := by
    let S_WY := QWY034.biUnion fun q => q.1 ∩ B034
    let S_RW := QRW.biUnion fun q => q.1 ∩ B034
    let S_T := (cblk c col).biUnion fun T => T.1 ∩ B034
    have hq_disj : ∀ a ∈ A, a.2 = col → ∀ b ∈ A, b.2 = col → a ≠ b → Disjoint a.1 b.1 := fun a ha hac b hb hbc hne =>
      (hA.2 a ha b hb hne).2 (hac.trans hbc.symm)
    have hWY_c : S_WY.card = QWY034.card := by
      rw [card_biUnion]
      · calc ∑ q ∈ QWY034, (q.1 ∩ B034).card = ∑ _q ∈ QWY034, 1 := sum_congr rfl fun q hq => by
              obtain ⟨hqA, _, ⟨a, ha⟩, ⟨y, hy⟩⟩ := mem_filter.mp hq
              obtain ⟨haq, ha034⟩ := mem_inter.mp ha; obtain ⟨hyq, hyY⟩ := mem_inter.mp hy
              have hay : a ≠ y := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ h034_sub ha034)
              obtain ⟨z, _, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) haq
              have hzy : y = z := (show y = a ∨ y = z by simpa [hqeq] using hyq).resolve_left hay.symm
              have heq1 : q.1 ∩ B034 = {a} := by
                ext u; simp only [mem_inter, mem_singleton, hqeq, ← hzy, mem_insert]
                exact ⟨fun ⟨hu, hu034⟩ => by rcases hu with rfl | rfl; rfl; exact (disjoint_left.mp hdisj_YW hyY (h034_sub hu034)).elim,
                       fun hu => by subst hu; exact ⟨Or.inl rfl, ha034⟩⟩
              rw [heq1, card_singleton]
          _ = QWY034.card := by simp
      · intro a ha b hb hab; exact disjoint_left.mpr fun v h1 h2 =>
          disjoint_left.mp (hq_disj a (mem_filter.mp ha).1 (mem_filter.mp ha).2.1 b (mem_filter.mp hb).1 (mem_filter.mp hb).2.1 hab)
            (mem_inter.mp h1).1 (mem_inter.mp h2).1
    have hRW_c : S_RW.card = d034 := card_biUnion fun a ha b hb hab =>
      disjoint_left.mpr fun v h1 h2 =>
        disjoint_left.mp (hq_disj a (mem_filter.mp ha).1 (mem_filter.mp ha).2.1 b (mem_filter.mp hb).1 (mem_filter.mp hb).2.1 hab)
          (mem_inter.mp h1).1 (mem_inter.mp h2).1
    have hT_c : S_T.card = ∑ T ∈ cblk c col, (T.1 ∩ B034).card := card_biUnion fun a ha b hb hab =>
      disjoint_left.mpr fun v h1 h2 => hc a b hab ⟨v, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hd1 : Disjoint S_WY S_RW := disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨a, ha, hva⟩ := mem_biUnion.mp h1; obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp h2
      have hne : a ≠ b := fun h => by
        subst h; obtain ⟨_, _, _, ⟨y, hy⟩⟩ := mem_filter.mp ha
        exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 ((mem_filter.mp hb).2.2.1 (mem_inter.mp hy).1)
      exact disjoint_left.mp (hq_disj a (mem_filter.mp ha).1 (mem_filter.mp ha).2.1 b (mem_filter.mp hb).1 (mem_filter.mp hb).2.1 hne)
        (mem_inter.mp hva).1 (mem_inter.mp hvb).1
    have hd2 : Disjoint (S_WY ∪ S_RW) S_T := disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp h2
      rcases mem_union.mp h1 with h | h
      · obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp h
        exact disjoint_left.mp (((hA.1 q (mem_filter.mp hq).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hq).2.1.symm)).symm)
          (mem_inter.mp hvq).1 (mem_inter.mp hvT).1
      · obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp h
        exact disjoint_left.mp (((hA.1 q (mem_filter.mp hq).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hq).2.1.symm)).symm)
          (mem_inter.mp hvq).1 (mem_inter.mp hvT).1
    have hsub : S_WY ∪ S_RW ∪ S_T ⊆ B034 := union_subset (union_subset (biUnion_subset.mpr fun _ _ => inter_subset_right) (biUnion_subset.mpr fun _ _ => inter_subset_right)) (biUnion_subset.mpr fun _ _ => inter_subset_right)
    have hle := card_le_card hsub; rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hB034_3, hWY_c, hRW_c, hT_c] at hle
    exact hle
  have h11 : 2 * (QWY12.card + QWY034.card + QRW.card) + 3 * csz c col ≤ 11 := by
    have hq_split : ∀ q ∈ QRW, (q.1 ∩ B12).card + (q.1 ∩ B034).card = 2 := fun q hq => by
      have hd : Disjoint (q.1 ∩ B12) (q.1 ∩ B034) := disjoint_left.mpr fun v h1 h2 =>
        disjoint_left.mp hdisj_12_034 (mem_inter.mp h1).2 (mem_inter.mp h2).2
      rw [← card_union_of_disjoint hd, ← inter_union_distrib_left, hun_W,
          inter_eq_left.mpr (mem_filter.mp hq).2.2.1, pair2 (hA.1 q (mem_filter.mp hq).1).1]
    have hd_sum : d12 + d034 = 2 * QRW.card := by
      dsimp only [d12, d034]; rw [← sum_add_distrib]
      calc ∑ q ∈ QRW, ((q.1 ∩ B12).card + (q.1 ∩ B034).card) = ∑ _q ∈ QRW, 2 := sum_congr rfl hq_split
        _ = 2 * QRW.card := by simp [mul_comm]
    have h3k : 3 * csz c col ≤ (∑ T ∈ cblk c col, (T.1 ∩ Y).card) + rem12 + ∑ T ∈ cblk c col, (T.1 ∩ B034).card := by
      calc 3 * csz c col = ∑ _T ∈ cblk c col, 3 := by simp [csz, mul_comm]
        _ ≤ ∑ T ∈ cblk c col, ((T.1 ∩ Y).card + (T.1 ∩ B12).card + (T.1 ∩ B034).card) := sum_le_sum fun T hT => by
            have hd1 : Disjoint (T.1 ∩ B12) (T.1 ∩ B034) := disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj_12_034 (mem_inter.mp h1).2 (mem_inter.mp h2).2
            have hW_e : (T.1 ∩ B12).card + (T.1 ∩ B034).card = (T.1 ∩ W).card := by
              rw [← card_union_of_disjoint hd1, ← inter_union_distrib_left, hun_W]
            have hd2 : Disjoint (T.1 ∩ Y) (T.1 ∩ W) := disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj_YW (mem_inter.mp h1).2 (mem_inter.mp h2).2
            have hu : (T.1 ∩ Y) ∪ (T.1 ∩ W) = T.1 := by
              ext u; simp only [mem_union, mem_inter]
              constructor; · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro huT; have hux : u ≠ x := fun h => hnoTx T hT (h ▸ huT)
                have := hun_V ▸ mem_univ u; simp only [mem_union, mem_insert, hux, false_or] at this
                rcases this with hY | hW
                · exact Or.inl ⟨huT, hY⟩
                · exact Or.inr ⟨huT, hW⟩
            have hcT := card_union_of_disjoint hd2; rw [hu] at hcT
            have h3 := (mem_filter.mp T.2).2; omega
        _ = (∑ T ∈ cblk c col, (T.1 ∩ Y).card) + rem12 + ∑ T ∈ cblk c col, (T.1 ∩ B034).card := by
            rw [sum_add_distrib, sum_add_distrib]
    have hsY_eq : ∑ T ∈ cblk c col, (T.1 ∩ Y).card = 6 - (QWY12.card + QWY034.card) := by rw [hQ_sum]; exact hcol_base.1
    omega
  have hQRW_ge : QRW.card ≤ d12 := by
    calc QRW.card = ∑ _q ∈ QRW, 1 := by simp
      _ ≤ ∑ q ∈ QRW, (q.1 ∩ B12).card := sum_le_sum fun q hq => card_pos.mpr (mem_filter.mp hq).2.2.2
  have hQRW_le2 : QRW.card ≤ 2 := by omega
  have hd_sum : d12 + d034 = 2 * QRW.card := by
    dsimp only [d12, d034]; rw [← sum_add_distrib]
    calc ∑ q ∈ QRW, ((q.1 ∩ B12).card + (q.1 ∩ B034).card) = ∑ _q ∈ QRW, 2 := sum_congr rfl fun q hq => by
          have hd : Disjoint (q.1 ∩ B12) (q.1 ∩ B034) := disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj_12_034 (mem_inter.mp h1).2 (mem_inter.mp h2).2
          rw [← card_union_of_disjoint hd, ← inter_union_distrib_left, hun_W,
              inter_eq_left.mpr (mem_filter.mp hq).2.2.1, pair2 (hA.1 q (mem_filter.mp hq).1).1]
      _ = 2 * QRW.card := by simp [mul_comm]
  have hadd_iff : (({ws 1, ws 2} : B), col) ∈ A ↔ d12 = 2 ∧ QRW.card = 1 := by
    constructor
    · intro h12A
      have hmem : (({ws 1, ws 2} : B), col) ∈ QRW := mem_filter.mpr ⟨h12A, rfl, h12_sub, ⟨ws 1, by simp [B12]⟩⟩
      have hcard1 : QRW.card = 1 := by
        have hpos_qrw : 0 < QRW.card := card_pos.mpr ⟨_, hmem⟩
        by_contra hne
        have h2 : QRW.card = 2 := by omega
        obtain ⟨q1, q2, h12ne, hq12⟩ := card_eq_two.mp h2
        have hd12 : d12 = (q1.1 ∩ B12).card + (q2.1 ∩ B12).card := by dsimp only [d12]; rw [hq12, sum_pair h12ne]
        have hge1 : 1 ≤ (q1.1 ∩ B12).card := card_pos.mpr (mem_filter.mp (hq12 ▸ mem_insert_self _ _)).2.2.2
        have hge2 : 1 ≤ (q2.1 ∩ B12).card := card_pos.mpr (mem_filter.mp (hq12 ▸ mem_insert_of_mem (mem_singleton_self _))).2.2.2
        rcases (show (({ws 1, ws 2} : B), col) = q1 ∨ (({ws 1, ws 2} : B), col) = q2 by simpa [hq12] using hmem) with h | h
        · rw [← h] at hd12; change d12 = (B12 ∩ B12).card + (q2.1 ∩ B12).card at hd12; rw [inter_self, hB12_2] at hd12; omega
        · rw [← h] at hd12; change d12 = (q1.1 ∩ B12).card + (B12 ∩ B12).card at hd12; rw [inter_self, hB12_2] at hd12; omega
      obtain ⟨q1, hq1⟩ := card_eq_one.mp hcard1
      have hq1_eq : q1 = (({ws 1, ws 2} : B), col) := (mem_singleton.mp (hq1 ▸ hmem)).symm
      exact ⟨by dsimp only [d12]; rw [hq1, sum_singleton, hq1_eq]; simp [B12, hB12_2], hcard1⟩
    · rintro ⟨hd2, hcard1⟩
      obtain ⟨q1, hq1⟩ := card_eq_one.mp hcard1
      have hq1m : q1 ∈ QRW := hq1 ▸ mem_singleton_self q1
      have hq1_c : (q1.1 ∩ B12).card = 2 := by dsimp only [d12] at hd2; rw [hq1, sum_singleton] at hd2; exact hd2
      have hq1_eq : q1.1 = B12 := by
        have hsub : q1.1 ∩ B12 ⊆ B12 := inter_subset_right
        have heq1 : q1.1 ∩ B12 = B12 := eq_of_subset_of_card_le hsub (by rw [hq1_c, hB12_2])
        have hsub2 : B12 ⊆ q1.1 := heq1 ▸ inter_subset_left
        exact (eq_of_subset_of_card_le hsub2 (by rw [hB12_2, pair2 (hA.1 q1 (mem_filter.mp hq1m).1).1])).symm
      exact (Prod.ext hq1_eq (mem_filter.mp hq1m).2.1 : q1 = (B12, col)) ▸ (mem_filter.mp hq1m).1
  have hf0_s8 := subA0_col_f0MinS8 hL hM hc hpos hws_inj hWeq hdisj_YW hun_V hnoTx hcol_k3
    (fun hf => (hf12 hf).1) ha034 haF (le_min hWT034_le (by omega : (∑ T ∈ cblk c col, (T.1 ∩ B034).card) ≤ 3 - QWY034.card - d034))
  have hsY_eq : ∑ T ∈ cblk c col, (T.1 ∩ Y).card = 6 - QWY12.card - QWY034.card := by
    have := hcol_base.1; rw [← hQ_sum] at this; omega
  rw [hsY_eq] at hf0_s8
  refine ⟨hQ_sum, hQRW_le2, by omega, ?_⟩
  let addS8 := if (({ws 1, ws 2} : B), col) ∈ A then 1 else 0
  have hro : ∃ ro : Nat,
      (ro = 0 ∧ QRW.card = 0 ∧ d12 = 0 ∧ d034 = 0 ∧ addS8 = 0) ∨
      (ro = 1 ∧ QRW.card = 1 ∧ d12 = 2 ∧ d034 = 0 ∧ addS8 = 1 ∧ f12 = 0 ∧ QWY12.card = 0) ∨
      (ro = 2 ∧ QRW.card = 1 ∧ d12 = 1 ∧ d034 = 1 ∧ addS8 = 0) ∨
      (ro = 3 ∧ QRW.card = 2 ∧ d12 = 2 ∧ d034 = 2 ∧ addS8 = 0) := by
    by_cases h0 : QRW.card = 0
    · refine ⟨0, Or.inl ⟨rfl, h0, by omega, by omega, ?_⟩⟩
      dsimp only [addS8]; rw [if_neg (fun h => by have := hadd_iff.mp h; omega)]
    · by_cases h1 : QRW.card = 1
      · by_cases hd2 : d12 = 2
        · have h12A : (({ws 1, ws 2} : B), col) ∈ A := hadd_iff.mpr ⟨hd2, h1⟩
          have hf0 : f12 = 0 := by
            rcases hf12_01 with h | h
            · exact h
            · exact ((hf12 h).2 h12A).elim
          refine ⟨1, Or.inr (Or.inl ⟨rfl, h1, hd2, by omega, by simp [addS8, h12A], hf0, by omega⟩)⟩
        · refine ⟨2, Or.inr (Or.inr (Or.inl ⟨rfl, h1, by omega, by omega, ?_⟩))⟩
          dsimp only [addS8]; rw [if_neg (fun h => hd2 (hadd_iff.mp h).1)]
      · refine ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega, ?_⟩))⟩
        dsimp only [addS8]; rw [if_neg (fun h => by have := hadd_iff.mp h; omega)]
  obtain ⟨ro, hopt⟩ := hro
  change f0MinS8 (6 - QWY12.card - QWY034.card) rem12 (min wT034 (3 - QWY034.card - d034)) (csz c col) f12 a034 aF cY ≤
    ∑ T ∈ cblk c col, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2 at hf0_s8
  have hcs8_le : (∑ T ∈ cblk c col, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) + addS8 ≤ maxS8 := hS8_le
  have hbest := bestS8For_le (wT12 := wT12) (wT034 := wT034) (f12 := f12) (a034 := a034) (aF := aF)
    (rWMax := rWMax) (maxS8 := maxS8) (p12 := QWY12.card) (p034 := QWY034.card) (k := csz c col)
    (rW := QRW.card) (rem12 := rem12) (cY := cY) (ro := ro) (d12 := d12) (d034 := d034) (addS8 := addS8)
    (by have := hcol_base.2.1; omega) hrW_le hWT12_le h11 hopt (by omega) (by omega) (by omega)
    (by omega) (by omega)
  exact hbest.trans (Nat.add_le_add_right hf0_s8 addS8)
lemma subA0_col0_s8_bound (hDp : DpA0E0Ok) {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {Y W : B} (hYcard : Y.card = 6) (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {i0 : I} (hA0 : (({x, ws 0} : B), i0) ∈ A)
    (hi0_Y : ∀ y ∈ Y, i0 ∈ used c A y)
    (hi0_noAY : ∀ q ∈ A, q.2 = i0 → ¬ q.1 ⊆ Y)
    (hno_xY : ∀ y ∈ Y, ∀ q ∈ A, ¬ (x ∈ q.1 ∧ y ∈ q.1))
    (hi0_k3 : csz c i0 ≤ 3)
    {wT12 wT34 f12 alpha0 : Nat}
    (hf12 : f12 = 1 → ∀ T ∈ cblk c i0, (T.1 ∩ ({ws 1, ws 2} : B)).card ≤ 1)
    (hno34 : ∀ T ∈ cblk c i0, (T.1 ∩ ({ws 3, ws 4} : B)).card ≤ 1)
    (ha0 : ∀ T ∈ cblk c i0, (T.1 ∩ W).card ≤ alpha0)
    (hWT12_le : ∑ T ∈ cblk c i0, (T.1 ∩ ({ws 1, ws 2} : B)).card ≤ wT12)
    (hWT34_le : ∑ T ∈ cblk c i0, (T.1 ∩ ({ws 3, ws 4} : B)).card ≤ wT34) :
    let QWY12 := A.filter fun q => q.2 = i0 ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty
    let QWY34 := A.filter fun q => q.2 = i0 ∧ (q.1 ∩ ({ws 3, ws 4} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty
    let c0Y := ∑ T ∈ cblk c i0, (T.1 ∩ Y).card.choose 2
    let c0S8 := ∑ T ∈ cblk c i0, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2
    QWY12.card + QWY34.card = (A.filter fun q => q.2 = i0 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ∧
    2 * (QWY12.card + QWY34.card) + 3 * csz c i0 ≤ 10 ∧
    col0MinS8 (6 - (QWY12.card + QWY34.card)) (min wT12 (2 - QWY12.card)) (min wT34 (2 - QWY34.card)) (csz c i0) f12 alpha0 c0Y ≤ c0S8 := by
  intro QWY12 QWY34 c0Y c0S8
  have hnoT_x : ∀ T ∈ cblk c i0, x ∉ T.1 := fun T hT hxT =>
    disjoint_left.mp ((hA.1 _ hA0).2 T (mem_filter.mp hT).2) hxT (by simp)
  have hnoT_w0 : ∀ T ∈ cblk c i0, ws 0 ∉ T.1 := fun T hT hw0T =>
    disjoint_left.mp ((hA.1 _ hA0).2 T (mem_filter.mp hT).2) hw0T (by simp)
  have hnoQ_w0 : ∀ q ∈ A, q.2 = i0 → (q.1 ∩ Y).Nonempty → ws 0 ∉ q.1 := fun q hqA hqc ⟨y, hy⟩ hw0q => by
    have hne : q ≠ ({x, ws 0}, i0) := fun h => by
      subst h; have hy1 := (mem_inter.mp hy).1
      rcases (show y = x ∨ y = ws 0 by simpa using hy1) with rfl | rfl
      · exact hxY (mem_inter.mp hy).2
      · exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (by rw [hWeq]; simp)
    exact disjoint_left.mp ((hA.2 q hqA _ hA0 hne).2 hqc) hw0q (by simp)
  have h12_sub : ({ws 1, ws 2} : B) ⊆ W := by
    rw [hWeq]; intro u hu; simp only [mem_insert, mem_singleton] at hu ⊢
    rcases hu with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have h34_sub : ({ws 3, ws 4} : B) ⊆ W := by
    rw [hWeq]; intro u hu; simp only [mem_insert, mem_singleton] at hu ⊢
    rcases hu with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hdisj_12_34 : Disjoint ({ws 1, ws 2} : B) ({ws 3, ws 4} : B) := disjoint_left.mpr fun u h1 h2 => by
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hws_inj.ne (by decide : (1 : Fin 5) ≠ 3) h
    · exact hws_inj.ne (by decide : (1 : Fin 5) ≠ 4) h
    · exact hws_inj.ne (by decide : (2 : Fin 5) ≠ 3) h
    · exact hws_inj.ne (by decide : (2 : Fin 5) ≠ 4) h
  have hT_034_eq : ∀ T ∈ cblk c i0, T.1 ∩ ({ws 0, ws 3, ws 4} : B) = T.1 ∩ ({ws 3, ws 4} : B) := fun T hT => by
    ext u; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨huT, rfl | h⟩
      · exact (hnoT_w0 T hT huT).elim
      · exact ⟨huT, h⟩
    · rintro ⟨huT, h⟩; exact ⟨huT, Or.inr h⟩
  have hcol_base := subA0_col_c2_and_s8 hDp hL hM hc hpos hA hws_inj hYcard hWeq hdisj_YW hxY hxW hun_V hi0_Y hi0_noAY hno_xY hnoT_x hi0_k3
  have hdisj_Q : Disjoint QWY12 QWY34 := disjoint_left.mpr fun q h1 h2 => by
    obtain ⟨hqA, _, ⟨a, ha⟩, ⟨y, hy⟩⟩ := mem_filter.mp h1
    obtain ⟨_, _, ⟨b, hb⟩, _⟩ := mem_filter.mp h2
    obtain ⟨haq, ha12⟩ := mem_inter.mp ha; obtain ⟨hbq, hb34⟩ := mem_inter.mp hb; obtain ⟨hyq, hyY⟩ := mem_inter.mp hy
    have hab : a ≠ b := fun h => disjoint_left.mp hdisj_12_34 ha12 (h ▸ hb34)
    have hay : a ≠ y := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ h12_sub ha12)
    have hby : b ≠ y := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ h34_sub hb34)
    have hsub3 : ({a, b, y} : B) ⊆ q.1 := fun u hu => by rcases (show u = a ∨ u = b ∨ u = y by simpa using hu) with rfl | rfl | rfl <;> assumption
    have hc3 : 3 ≤ q.1.card := by have := card_le_card hsub3; rw [card_insert_of_notMem (by simp [hab, hay]), card_pair hby] at this; exact this
    have := pair2 (hA.1 q hqA).1; omega
  have hun_Q : QWY12 ∪ QWY34 = A.filter fun q => q.2 = i0 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty := by
    ext q; simp only [mem_union, QWY12, QWY34, mem_filter]
    constructor
    · rintro (⟨h1, h2, ⟨a, ha⟩, h4⟩ | ⟨h1, h2, ⟨a, ha⟩, h4⟩)
      · exact ⟨h1, h2, ⟨a, mem_inter.mpr ⟨(mem_inter.mp ha).1, h12_sub (mem_inter.mp ha).2⟩⟩, h4⟩
      · exact ⟨h1, h2, ⟨a, mem_inter.mpr ⟨(mem_inter.mp ha).1, h34_sub (mem_inter.mp ha).2⟩⟩, h4⟩
    · rintro ⟨h1, h2, ⟨a, ha⟩, h4⟩
      obtain ⟨haq, haW⟩ := mem_inter.mp ha
      rw [hWeq] at haW
      rcases (show a = ws 0 ∨ a = ws 1 ∨ a = ws 2 ∨ a = ws 3 ∨ a = ws 4 by simpa using haW) with rfl | rfl | rfl | rfl | rfl
      · exact (hnoQ_w0 q h1 h2 h4 haq).elim
      · exact Or.inl ⟨h1, h2, ⟨ws 1, mem_inter.mpr ⟨haq, by simp⟩⟩, h4⟩
      · exact Or.inl ⟨h1, h2, ⟨ws 2, mem_inter.mpr ⟨haq, by simp⟩⟩, h4⟩
      · exact Or.inr ⟨h1, h2, ⟨ws 3, mem_inter.mpr ⟨haq, by simp⟩⟩, h4⟩
      · exact Or.inr ⟨h1, h2, ⟨ws 4, mem_inter.mpr ⟨haq, by simp⟩⟩, h4⟩
  have hQ_sum : QWY12.card + QWY34.card = (A.filter fun q => q.2 = i0 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card := by
    rw [← card_union_of_disjoint hdisj_Q, hun_Q]
  have hpair_disj (S0 : B) (hS0W : S0 ⊆ W) (hS0_2 : S0.card = 2) :
      (A.filter fun q => q.2 = i0 ∧ (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
      (∑ T ∈ cblk c i0, (T.1 ∩ S0).card) ≤ 2 := by
    let QS := A.filter fun q => q.2 = i0 ∧ (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty
    let UQ := QS.biUnion fun q => q.1 ∩ S0
    let UT := (cblk c i0).biUnion fun T => T.1 ∩ S0
    have hd : Disjoint UQ UT := disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨q, hq, hvq⟩ := mem_biUnion.mp h1; obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp h2
      exact disjoint_left.mp (((hA.1 q (mem_filter.mp hq).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hq).2.1.symm)).symm)
        (mem_inter.mp hvq).1 (mem_inter.mp hvT).1
    have hUQ : UQ.card = QS.card := by
      rw [card_biUnion]
      · calc ∑ q ∈ QS, (q.1 ∩ S0).card = ∑ _q ∈ QS, 1 := sum_congr rfl fun q hq => by
              obtain ⟨hqA, _, ⟨a, ha⟩, ⟨y, hy⟩⟩ := mem_filter.mp hq
              obtain ⟨haq, haS⟩ := mem_inter.mp ha; obtain ⟨hyq, hyY⟩ := mem_inter.mp hy
              have hay : a ≠ y := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ hS0W haS)
              obtain ⟨z, _, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) haq
              have hzy : y = z := (show y = a ∨ y = z by simpa [hqeq] using hyq).resolve_left hay.symm
              have heq1 : q.1 ∩ S0 = {a} := by
                ext u; simp only [mem_inter, mem_singleton, hqeq, ← hzy, mem_insert]
                constructor
                · rintro ⟨rfl | rfl, huS⟩
                  · rfl
                  · exact (disjoint_left.mp hdisj_YW hyY (hS0W huS)).elim
                · rintro rfl; exact ⟨Or.inl rfl, haS⟩
              rw [heq1, card_singleton]
          _ = QS.card := by simp
      · intro a ha b hb hab; exact disjoint_left.mpr fun v h1 h2 =>
          disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab).2
            ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm)) (mem_inter.mp h1).1 (mem_inter.mp h2).1
    have hUT : UT.card = ∑ T ∈ cblk c i0, (T.1 ∩ S0).card := card_biUnion fun a ha b hb hab =>
      disjoint_left.mpr fun v h1 h2 => hc a b hab ⟨v, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hle : (UQ ∪ UT).card ≤ S0.card := card_le_card (union_subset (biUnion_subset.mpr fun _ _ => inter_subset_right) (biUnion_subset.mpr fun _ _ => inter_subset_right))
    rw [card_union_of_disjoint hd, hUQ, hUT, hS0_2] at hle; exact hle
  have h12_le2 : QWY12.card + (∑ T ∈ cblk c i0, (T.1 ∩ ({ws 1, ws 2} : B)).card) ≤ 2 :=
    hpair_disj {ws 1, ws 2} h12_sub (card_pair (hws_inj.ne (by decide : (1 : Fin 5) ≠ 2)))
  have h34_le2 : QWY34.card + (∑ T ∈ cblk c i0, (T.1 ∩ ({ws 3, ws 4} : B)).card) ≤ 2 :=
    hpair_disj {ws 3, ws 4} h34_sub (card_pair (hws_inj.ne (by decide : (3 : Fin 5) ≠ 4)))
  have h3k_le : 3 * csz c i0 ≤ (∑ T ∈ cblk c i0, (T.1 ∩ Y).card) + (∑ T ∈ cblk c i0, (T.1 ∩ ({ws 1, ws 2} : B)).card) +
      (∑ T ∈ cblk c i0, (T.1 ∩ ({ws 3, ws 4} : B)).card) := by
    calc 3 * csz c i0 = ∑ _T ∈ cblk c i0, 3 := by simp [csz, mul_comm]
      _ ≤ ∑ T ∈ cblk c i0, ((T.1 ∩ Y).card + (T.1 ∩ ({ws 1, ws 2} : B)).card + (T.1 ∩ ({ws 3, ws 4} : B)).card) := sum_le_sum fun T hT => by
          have hd1 : Disjoint (T.1 ∩ ({ws 1, ws 2} : B)) (T.1 ∩ ({ws 3, ws 4} : B)) := disjoint_left.mpr fun v h1 h2 =>
            disjoint_left.mp hdisj_12_34 (mem_inter.mp h1).2 (mem_inter.mp h2).2
          have huW : (T.1 ∩ ({ws 1, ws 2} : B)) ∪ (T.1 ∩ ({ws 3, ws 4} : B)) = T.1 ∩ W := by
            ext u; simp only [mem_union, mem_inter, hWeq, mem_insert, mem_singleton]
            constructor
            · rintro (⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩)
              · exact ⟨h, Or.inr (Or.inl rfl)⟩
              · exact ⟨h, Or.inr (Or.inr (Or.inl rfl))⟩
              · exact ⟨h, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
              · exact ⟨h, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
            · rintro ⟨huT, rfl | rfl | rfl | rfl | rfl⟩
              · exact (hnoT_w0 T hT huT).elim
              · exact Or.inl ⟨huT, Or.inl rfl⟩
              · exact Or.inl ⟨huT, Or.inr rfl⟩
              · exact Or.inr ⟨huT, Or.inl rfl⟩
              · exact Or.inr ⟨huT, Or.inr rfl⟩
          have hWe : (T.1 ∩ ({ws 1, ws 2} : B)).card + (T.1 ∩ ({ws 3, ws 4} : B)).card = (T.1 ∩ W).card := by
            rw [← card_union_of_disjoint hd1, huW]
          have hd2 : Disjoint (T.1 ∩ Y) (T.1 ∩ W) := disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj_YW (mem_inter.mp h1).2 (mem_inter.mp h2).2
          have hu : (T.1 ∩ Y) ∪ (T.1 ∩ W) = T.1 := by
            ext u; simp only [mem_union, mem_inter]
            constructor; · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro huT; have hux : u ≠ x := fun h => hnoT_x T hT (h ▸ huT)
              have := hun_V ▸ mem_univ u; simp only [mem_union, mem_insert, hux, false_or] at this
              rcases this with hY | hW
              · exact Or.inl ⟨huT, hY⟩
              · exact Or.inr ⟨huT, hW⟩
          have hcT := card_union_of_disjoint hd2; rw [hu] at hcT
          have h3 := (mem_filter.mp T.2).2; omega
      _ = _ := by rw [sum_add_distrib, sum_add_distrib]
  have hsY_eq : ∑ T ∈ cblk c i0, (T.1 ∩ Y).card = 6 - (QWY12.card + QWY34.card) := by rw [hQ_sum]; exact hcol_base.1
  have h10 : 2 * (QWY12.card + QWY34.card) + 3 * csz c i0 ≤ 10 := by omega
  have hrem034 : ∑ T ∈ cblk c i0, (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card ≤ min wT34 (2 - QWY34.card) := by
    rw [sum_congr rfl fun T hT => congrArg Finset.card (hT_034_eq T hT)]
    exact le_min hWT34_le (by omega)
  have hf0 := subA0_col_f0MinS8 hL hM hc hpos hws_inj hWeq hdisj_YW hun_V hnoT_x hi0_k3 hf12
    (fun T hT => by rw [hT_034_eq T hT]; exact hno34 T hT) ha0 hrem034
  rw [hsY_eq] at hf0
  refine ⟨hQ_sum, h10, ?_⟩
  exact (col0MinS8_le (by omega) (le_min hWT12_le (by omega))).trans hf0
lemma sa0_buW_bits (m1 m2 w : Nat) (hw : w < 5) :
    buW m1 m2 w < 8 ∧
    (bit (buW m1 m2 w) 0 = true → w = 1 ∨ bit m1 w = true) ∧
    (bit (buW m1 m2 w) 1 = true → w = 2 ∨ bit m2 w = true) ∧
    (bit (buW m1 m2 w) 2 = true → w = 3 ∨ w = 4) := by
  unfold buW
  generalize bit m1 w = x
  generalize bit m2 w = y
  have h : ∀ (k : Fin 5) (x y : Bool),
      let base := match k.1 with | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 4 | _ => 0
      let a := if x then or3 base 1 else base
      let v := if y then or3 a 2 else a
      v < 8 ∧
      (bit v 0 = true → k.1 = 1 ∨ x = true) ∧
      (bit v 1 = true → k.1 = 2 ∨ y = true) ∧
      (bit v 2 = true → k.1 = 3 ∨ k.1 = 4) := by decide
  exact h ⟨w, hw⟩ x y
set_option maxHeartbeats 800000 in
lemma subA0_w_props {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hYeq : Y = nb (remaining M A) x) (hYcard : Y.card = 6) (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    (hf0x : ∃ f0 : I, f0 ∉ used c A x ∧ f0 ∉ used c A (ws 0))
    (hF0_12 : ∀ f : I, f ∉ used c A x → f ∈ used c A (ws 1) ∧ f ∈ used c A (ws 2))
    (hA0 : (({x, ws 0} : B), is 0) ∈ A) (hA1 : (({x, ws 1} : B), is 1) ∈ A) (hA2 : (({x, ws 2} : B), is 2) ∈ A)
    {B1 B2 T0 : ↑(Triples M)} (hT0 : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    (hB1c : c B1 = is 1) (hB2c : c B2 = is 2)
    {m1 m2 csz3 ew badE : Nat}
    (hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    (hm1_pop : pop5 m1 = (B1.1 ∩ W).card) (hm2_pop : pop5 m2 = (B2.1 ∩ W).card)
    (hcsz3_td : csz3 = 1 → 3 ≤ td M (ws 3) ∧ 3 ≤ td M (ws 4))
    (hcsz3_4 : csz3 = 4 → ∀ k : Fin 5, k.1 < 3 → is 3 ∈ tc c (ws k))
    (hbadE_free : ∀ k : Fin 5, ∀ j : Fin 5, k ≠ j →
      (∃ q ∈ A, q.2 ∉ used c A x ∧ q.1 = {ws k, ws j}) → bit badE (edgeIdx k.1 j.1) = false)
    (hew_deg : ∀ k : Fin 5, degW ew k.1 = (nb (remaining M A) (ws k) ∩ W).card)
    (hr6 : ∀ v : V, rdeg M A v ≤ 6)
    (hswap5 : ∀ k : Fin 5, 0 < (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card → 5 ≤ rdeg M A (ws k))
    (hcsz3_p34 : csz3 = 1 → (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws 3 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = 0 ∧
                            (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws 4 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = 0)
    (k : Fin 5) :
    let E := remaining M A
    let pzS := A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
    let p_w := pzS.card
    let r_w := if 0 < p_w then rdeg M A (ws k) else degW ew k.1
    let ba := if k.1 < 3 then 1 else 0
    r_w ≤ rdeg M A (ws k) ∧
    degW ew k.1 ≤ r_w ∧
    r_w - degW ew k.1 ≤ (nb E (ws k) ∩ Y).card ∧
    (0 < p_w → r_w = rdeg M A (ws k) ∧ r_w - degW ew k.1 = (nb E (ws k) ∩ Y).card) ∧
    okW m1 m2 csz3 ew badE k.1 p_w r_w = true ∧
    ac A (ws k) ≤ maxAc2W m1 m2 csz3 badE k.1 p_w r_w ∧
    acMinW m1 m2 csz3 k.1 p_w r_w ≤ ac A (ws k) ∧
    (used c A (ws k)).card ≤ uHi0W m1 m2 csz3 badE k.1 p_w r_w ∧
    pd M (ws k) ≤ r_w + maxAc2W m1 m2 csz3 badE k.1 p_w r_w ∧
    pdTotW m1 m2 csz3 ew k.1 p_w r_w ≤ pd M (ws k) + (nb E (ws k) ∩ Y).card + p_w ∧
    ruTotW m1 m2 ew k.1 p_w r_w ≤ rdeg M A (ws k) + (used c A (ws k)).card + (nb E (ws k) ∩ Y).card ∧
    tdEffW m1 m2 csz3 badE k.1 p_w r_w ≤ td M (ws k) ∧
    qdW m1 m2 k.1 ≤ (M.filter fun b => b.card = 4 ∧ ws k ∈ b).card ∧
    (nb E (ws k) ∩ Y).card + p_w + uYW m1 m2 k.1 ≤ 6 ∧
    ba + p_w ≤ ac A (ws k) ∧
    pop3 (buW m1 m2 k.1) + mfW k.1 p_w ≤ (used c A (ws k)).card := by
  intro E pzS p_w r_w ba
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
  have hwkW : ws k ∈ W := by rw [hWeq]; fin_cases k <;> simp
  have hwkx : ws k ≠ x := fun h => hxW (h ▸ hwkW)
  have hwk_notY : ws k ∉ Y := fun h => disjoint_left.mp hdisj_YW h hwkW
  have hno_x_E : ({x, ws k} : B) ∉ E := fun h => hwk_notY (by rw [hYeq]; exact mem_nb.mpr h)
  have hnb_split : degW ew k.1 + (nb E (ws k) ∩ Y).card = rdeg M A (ws k) := by
    rw [hew_deg k]
    have hd : Disjoint (nb E (ws k) ∩ W) (nb E (ws k) ∩ Y) := disjoint_left.mpr fun v h1 h2 =>
      disjoint_left.mp hdisj_YW (mem_inter.mp h2).2 (mem_inter.mp h1).2
    have hu : (nb E (ws k) ∩ W) ∪ (nb E (ws k) ∩ Y) = nb E (ws k) := by
      ext v; simp only [mem_union, mem_inter]
      constructor; · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        have hvx : v ≠ x := fun h => hno_x_E (by rw [Finset.pair_comm]; exact h ▸ mem_nb.mp hv)
        have := hun_V ▸ mem_univ v; simp only [mem_union, mem_insert, hvx, false_or] at this
        rcases this with hY | hW
        · exact Or.inr ⟨hv, hY⟩
        · exact Or.inl ⟨hv, hW⟩
    rw [← card_union_of_disjoint hd, hu, nb_card hE2 (ws k)]; rfl
  have hrw_le : r_w ≤ rdeg M A (ws k) := by dsimp only [r_w]; split_ifs <;> omega
  have hdeg_le : degW ew k.1 ≤ r_w := by dsimp only [r_w]; split_ifs <;> omega
  have hnw_le : r_w - degW ew k.1 ≤ (nb E (ws k) ∩ Y).card := by dsimp only [r_w]; split_ifs <;> omega
  have hB1_x : x ∉ B1.1 := fun hx1 => disjoint_left.mp ((hA.1 _ hA1).2 B1 hB1c) hx1 (by simp)
  have hB2_x : x ∉ B2.1 := fun hx2 => disjoint_left.mp ((hA.1 _ hA2).2 B2 hB2c) hx2 (by simp)
  have hB1_Y_ge : 3 - pop5 m1 ≤ (B1.1 ∩ Y).card := by
    have hd : Disjoint (B1.1 ∩ W) (B1.1 ∩ Y) := disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj_YW (mem_inter.mp h2).2 (mem_inter.mp h1).2
    have hu : (B1.1 ∩ W) ∪ (B1.1 ∩ Y) = B1.1 := by
      ext v; simp only [mem_union, mem_inter]; constructor; · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
      · intro hv; have hvx : v ≠ x := fun h => hB1_x (h ▸ hv)
        have := hun_V ▸ mem_univ v; simp only [mem_union, mem_insert, hvx, false_or] at this
        rcases this with hY | hW
        · exact Or.inr ⟨hv, hY⟩
        · exact Or.inl ⟨hv, hW⟩
    have hc' := card_union_of_disjoint hd; rw [hu, ← hm1_pop] at hc'
    have h3 := (mem_filter.mp B1.2).2; omega
  have hB2_Y_ge : 3 - pop5 m2 ≤ (B2.1 ∩ Y).card := by
    have hd : Disjoint (B2.1 ∩ W) (B2.1 ∩ Y) := disjoint_left.mpr fun v h1 h2 => disjoint_left.mp hdisj_YW (mem_inter.mp h2).2 (mem_inter.mp h1).2
    have hu : (B2.1 ∩ W) ∪ (B2.1 ∩ Y) = B2.1 := by
      ext v; simp only [mem_union, mem_inter]; constructor; · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
      · intro hv; have hvx : v ≠ x := fun h => hB2_x (h ▸ hv)
        have := hun_V ▸ mem_univ v; simp only [mem_union, mem_insert, hvx, false_or] at this
        rcases this with hY | hW
        · exact Or.inr ⟨hv, hY⟩
        · exact Or.inl ⟨hv, hW⟩
    have hc' := card_union_of_disjoint hd; rw [hu, ← hm2_pop] at hc'
    have h3 := (mem_filter.mp B2.2).2; omega
  have hY_disj6 : (nb E (ws k) ∩ Y).card + p_w + uYW m1 m2 k.1 ≤ 6 := by
    let Y_E := nb E (ws k) ∩ Y
    let Y_P := Y.filter fun y => ∃ q ∈ pzS, y ∈ q.1
    let Y_B1 := if ws k ∈ B1.1 then B1.1 ∩ Y else ∅
    let Y_B2 := if ws k ∈ B2.1 then B2.1 ∩ Y else ∅
    have hYP_ge : p_w ≤ Y_P.card := by
      have hex : ∀ q ∈ pzS, ∃ y ∈ Y, q.1 = {ws k, y} := fun q hq => by
        obtain ⟨hqA, _, hwkq, ⟨y, hy⟩⟩ := mem_filter.mp hq
        obtain ⟨hyq, hyY⟩ := mem_inter.mp hy
        have hwy : ws k ≠ y := fun h => hwk_notY (h ▸ hyY)
        obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
        exact ⟨y, hyY, by rw [hz, (show y = ws k ∨ y = z by simpa [hz] using hyq).resolve_left hwy.symm]⟩
      choose fy hfy using hex
      refine card_le_card_of_injOn (fun q => if h : q ∈ pzS then fy q h else x) ?_ ?_
      · intro q hq; have hq' := mem_coe.mp hq; simp only [hq', dite_true]
        exact mem_coe.mpr (mem_filter.mpr ⟨(hfy q hq').1, q, hq', by rw [(hfy q hq').2]; simp⟩)
      · intro a ha b hb heq; have ha' := mem_coe.mp ha; have hb' := mem_coe.mp hb; simp only [ha', hb', dite_true] at heq
        by_contra hne; exact (hA.2 a (mem_filter.mp ha').1 b (mem_filter.mp hb').1 hne).1
          ((hfy a ha').2.trans (by rw [heq]; exact (hfy b hb').2.symm))
    have hno_pair_B (B0 : ↑(Triples M)) (hwB : ws k ∈ B0.1) (y : V) (hyB : y ∈ B0.1) (hyY : y ∈ Y) :
        ({ws k, y} : B) ∉ Pairs M := fun hp =>
      E19H4Absorb7Pd9.lin_disj_pair_triple hL hM (T := B0) (fun h => hwk_notY (by rw [h]; exact hyY)) hwB hyB hp
    have hd_EP : Disjoint Y_E Y_P := disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨hyY, q, hq, hyq⟩ := mem_filter.mp h2
      obtain ⟨hqA, _, hwkq, _⟩ := mem_filter.mp hq
      have hwy : ws k ≠ y := fun h => hwk_notY (h ▸ hyY)
      obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
      have hqeq : q.1 = {ws k, y} := by rw [hz, (show y = ws k ∨ y = z by simpa [hz] using hyq).resolve_left hwy.symm]
      exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨q, hqA, hqeq⟩)
    have hd_EB1 : Disjoint Y_E Y_B1 := disjoint_left.mpr fun y h1 h2 => by
      dsimp only [Y_B1] at h2; split_ifs at h2 with hwB
      · exact hno_pair_B B1 hwB y (mem_inter.mp h2).1 (mem_inter.mp h2).2 (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1
      · simp at h2
    have hd_EB2 : Disjoint Y_E Y_B2 := disjoint_left.mpr fun y h1 h2 => by
      dsimp only [Y_B2] at h2; split_ifs at h2 with hwB
      · exact hno_pair_B B2 hwB y (mem_inter.mp h2).1 (mem_inter.mp h2).2 (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1
      · simp at h2
    have hd_PB1 : Disjoint Y_P Y_B1 := disjoint_left.mpr fun y h1 h2 => by
      dsimp only [Y_B1] at h2; split_ifs at h2 with hwB
      · obtain ⟨hyY, q, hq, hyq⟩ := mem_filter.mp h1
        obtain ⟨hqA, _, hwkq, _⟩ := mem_filter.mp hq
        have hwy : ws k ≠ y := fun h => hwk_notY (h ▸ hyY)
        obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
        have hqeq : q.1 = {ws k, y} := by rw [hz, (show y = ws k ∨ y = z by simpa [hz] using hyq).resolve_left hwy.symm]
        exact hno_pair_B B1 hwB y (mem_inter.mp h2).1 hyY (hqeq ▸ (hA.1 q hqA).1)
      · simp at h2
    have hd_PB2 : Disjoint Y_P Y_B2 := disjoint_left.mpr fun y h1 h2 => by
      dsimp only [Y_B2] at h2; split_ifs at h2 with hwB
      · obtain ⟨hyY, q, hq, hyq⟩ := mem_filter.mp h1
        obtain ⟨hqA, _, hwkq, _⟩ := mem_filter.mp hq
        have hwy : ws k ≠ y := fun h => hwk_notY (h ▸ hyY)
        obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
        have hqeq : q.1 = {ws k, y} := by rw [hz, (show y = ws k ∨ y = z by simpa [hz] using hyq).resolve_left hwy.symm]
        exact hno_pair_B B2 hwB y (mem_inter.mp h2).1 hyY (hqeq ▸ (hA.1 q hqA).1)
      · simp at h2
    have hd_B12 : Disjoint Y_B1 Y_B2 := disjoint_left.mpr fun y h1 h2 => by
      dsimp only [Y_B1, Y_B2] at h1 h2; split_ifs at h1 h2 with hw1 hw2
      · have hne : B1.1 ≠ B2.1 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hB1c.symm.trans ((congrArg c (Subtype.ext h)).trans hB2c))
        have hlin := QuadFrame.linear hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1) B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1) hne
        have hwy : ws k ≠ y := fun h => hwk_notY (h ▸ (mem_inter.mp h1).2)
        have hsub : ({ws k, y} : B) ⊆ B1.1 ∩ B2.1 := fun u hu => mem_inter.mpr
          ⟨by rcases (show u = ws k ∨ u = y by simpa using hu) with rfl | rfl; exact hw1; exact (mem_inter.mp h1).1,
           by rcases (show u = ws k ∨ u = y by simpa using hu) with rfl | rfl; exact hw2; exact (mem_inter.mp h2).1⟩
        have hc' := (card_le_card hsub).trans hlin; rw [card_pair hwy] at hc'; omega
      all_goals simp at h1 h2
    have hsub : (Y_E ∪ Y_P) ∪ (Y_B1 ∪ Y_B2) ⊆ Y :=
      union_subset (union_subset inter_subset_right (filter_subset _ _))
        (union_subset (by dsimp only [Y_B1]; split_ifs; exact inter_subset_right; exact empty_subset _)
                      (by dsimp only [Y_B2]; split_ifs; exact inter_subset_right; exact empty_subset _))
    have hle := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd_EB1, hd_EB2⟩, disjoint_union_right.mpr ⟨hd_PB1, hd_PB2⟩⟩),
        card_union_of_disjoint hd_EP, card_union_of_disjoint hd_B12, hYcard] at hle
    have huY_le : uYW m1 m2 k.1 ≤ Y_B1.card + Y_B2.card := by
      unfold uYW; rw [hm1_bit k, hm2_bit k]; dsimp only [Y_B1, Y_B2]
      have h1 : (if decide (ws k ∈ B1.1) = true then 3 - pop5 m1 else 0) ≤ (if ws k ∈ B1.1 then B1.1 ∩ Y else ∅).card := by
        by_cases hm : ws k ∈ B1.1
        · simp [hm, hB1_Y_ge]
        · simp [hm]
      have h2 : (if decide (ws k ∈ B2.1) = true then 3 - pop5 m2 else 0) ≤ (if ws k ∈ B2.1 then B2.1 ∩ Y else ∅).card := by
        by_cases hm : ws k ∈ B2.1
        · simp [hm, hB2_Y_ge]
        · simp [hm]
      omega
    change (nb E (ws k) ∩ Y).card + Y_P.card + (Y_B1.card + Y_B2.card) ≤ 6 at hle
    omega
  have htd0_le : td0W m1 m2 k.1 ≤ td M (ws k) := by
    let S_t : Finset (↑(Triples M)) :=
      (if ws k ∈ B1.1 then {B1} else ∅) ∪ (if ws k ∈ B2.1 then {B2} else ∅) ∪ (if 3 ≤ k.1 then {T0} else ∅)
    have hB12 : B1 ≠ B2 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hB1c.symm.trans ((congrArg c h).trans hB2c))
    have hB1T : B1 ≠ T0 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) (hB1c.symm.trans ((congrArg c h).trans hT0c))
    have hB2T : B2 ≠ T0 := fun h => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) (hB2c.symm.trans ((congrArg c h).trans hT0c))
    have hsub : S_t ⊆ ti (M := M) (ws k) := by
      intro T hT; simp only [S_t, mem_union] at hT
      rcases hT with (h1 | h2) | h3
      · split_ifs at h1 with hw1
        · rw [mem_singleton.mp h1]; exact mem_filter.mpr ⟨mem_attach _ _, hw1⟩
        · simp at h1
      · split_ifs at h2 with hw2
        · rw [mem_singleton.mp h2]; exact mem_filter.mpr ⟨mem_attach _ _, hw2⟩
        · simp at h2
      · split_ifs at h3 with hk3
        · rw [mem_singleton.mp h3]; exact mem_filter.mpr ⟨mem_attach _ _, by rw [hT0]; clear * - hk3; fin_cases k <;> simp at hk3 ⊢⟩
        · simp at h3
    have hd1 : Disjoint (if ws k ∈ B1.1 then ({B1} : Finset _) else ∅) (if ws k ∈ B2.1 then {B2} else ∅) := by
      clear * - hB12; split_ifs <;> simp [hB12]
    have hd2 : Disjoint ((if ws k ∈ B1.1 then ({B1} : Finset _) else ∅) ∪ (if ws k ∈ B2.1 then {B2} else ∅)) (if 3 ≤ k.1 then {T0} else ∅) := by
      clear * - hB1T hB2T; rw [disjoint_union_left]; constructor <;> (split_ifs <;> simp [hB1T, hB2T])
    have hc' := card_le_card hsub; rw [ti_card, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc'
    unfold td0W; rw [hm1_bit k, hm2_bit k]
    have c1 : b2n (decide (ws k ∈ B1.1)) = (if ws k ∈ B1.1 then ({B1} : Finset _) else ∅).card := by split_ifs <;> simp [b2n, *]
    have c2' : b2n (decide (ws k ∈ B2.1)) = (if ws k ∈ B2.1 then ({B2} : Finset _) else ∅).card := by split_ifs <;> simp [b2n, *]
    have c3 : (if Nat.ble 3 k.1 = true then 1 else 0) = (if 3 ≤ k.1 then ({T0} : Finset _) else ∅).card := by
      simp only [Nat.ble_eq]; split_ifs <;> simp
    omega
  have htdMin_le : tdMinW m1 m2 csz3 k.1 ≤ td M (ws k) := by
    unfold tdMinW; dsimp only
    split_ifs with h4 h1
    · simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h4
      obtain ⟨T3, hwk3, hT3c⟩ := mem_tc.mp (hcsz3_4 h4.1 k h4.2)
      let S_t : Finset (↑(Triples M)) :=
        (if ws k ∈ B1.1 then {B1} else ∅) ∪ (if ws k ∈ B2.1 then {B2} else ∅) ∪ {T3}
      have hB12 : B1 ≠ B2 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hB1c.symm.trans ((congrArg c h).trans hB2c))
      have hB13 : B1 ≠ T3 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 3) (hB1c.symm.trans ((congrArg c h).trans hT3c))
      have hB23 : B2 ≠ T3 := fun h => his_inj.ne (by decide : (2 : Fin 4) ≠ 3) (hB2c.symm.trans ((congrArg c h).trans hT3c))
      have hsub : S_t ⊆ ti (M := M) (ws k) := by
        intro T hT; simp only [S_t, mem_union] at hT
        rcases hT with (h1' | h2') | h3'
        · split_ifs at h1' with hw1
          · rw [mem_singleton.mp h1']; exact mem_filter.mpr ⟨mem_attach _ _, hw1⟩
          · simp at h1'
        · split_ifs at h2' with hw2
          · rw [mem_singleton.mp h2']; exact mem_filter.mpr ⟨mem_attach _ _, hw2⟩
          · simp at h2'
        · rw [mem_singleton.mp h3']; exact mem_filter.mpr ⟨mem_attach _ _, hwk3⟩
      have hd1 : Disjoint (if ws k ∈ B1.1 then ({B1} : Finset _) else ∅) (if ws k ∈ B2.1 then {B2} else ∅) := by
        clear * - hB12; split_ifs <;> simp [hB12]
      have hd2 : Disjoint ((if ws k ∈ B1.1 then ({B1} : Finset _) else ∅) ∪ (if ws k ∈ B2.1 then {B2} else ∅)) {T3} := by
        clear * - hB13 hB23; rw [disjoint_union_left]; constructor <;> (split_ifs <;> simp [hB13, hB23])
      have hc' := card_le_card hsub; rw [ti_card, card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton] at hc'
      unfold td0W; rw [hm1_bit k, hm2_bit k]
      have hble : Nat.ble 3 k.1 = false := by
        cases h : Nat.ble 3 k.1
        · rfl
        · rw [Nat.ble_eq] at h; have := h4.2; omega
      rw [hble]
      have c1 : b2n (decide (ws k ∈ B1.1)) = (if ws k ∈ B1.1 then ({B1} : Finset _) else ∅).card := by split_ifs <;> simp [b2n, *]
      have c2' : b2n (decide (ws k ∈ B2.1)) = (if ws k ∈ B2.1 then ({B2} : Finset _) else ∅).card := by split_ifs <;> simp [b2n, *]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
    · simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h1
      have h34 := hcsz3_td h1.1
      have hk34 : k = 3 ∨ k = 4 := by clear * - h1; fin_cases k <;> simp at h1 ⊢
      rw [maxN_eq]
      rcases hk34 with rfl | rfl
      · exact max_le htd0_le h34.1
      · exact max_le htd0_le h34.2
    · exact htd0_le
  have hqd_le : qdW m1 m2 k.1 ≤ (M.filter fun b => b.card = 4 ∧ ws k ∈ b).card := by
    let Q_t : S :=
      (if ws k ∈ B1.1 ∧ pop5 m1 = 4 then {B1.1} else ∅) ∪ (if ws k ∈ B2.1 ∧ pop5 m2 = 4 then {B2.1} else ∅)
    have hB12 : B1.1 ≠ B2.1 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hB1c.symm.trans ((congrArg c (Subtype.ext h)).trans hB2c))
    have hsub : Q_t ⊆ M.filter fun b => b.card = 4 ∧ ws k ∈ b := by
      intro b hb; simp only [Q_t, mem_union] at hb
      rcases hb with h1 | h2
      · split_ifs at h1 with h
        · rw [mem_singleton.mp h1]
          have hle4 := QuadFrame.maxSize hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1)
          have hge4 : 4 ≤ B1.1.card := h.2 ▸ hm1_pop ▸ card_le_card inter_subset_left
          exact mem_filter.mpr ⟨(mem_filter.mp B1.2).1, by omega, h.1⟩
        · simp at h1
      · split_ifs at h2 with h
        · rw [mem_singleton.mp h2]
          have hle4 := QuadFrame.maxSize hL B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1)
          have hge4 : 4 ≤ B2.1.card := h.2 ▸ hm2_pop ▸ card_le_card inter_subset_left
          exact mem_filter.mpr ⟨(mem_filter.mp B2.2).1, by omega, h.1⟩
        · simp at h2
    have hd : Disjoint (if ws k ∈ B1.1 ∧ pop5 m1 = 4 then ({B1.1} : S) else ∅) (if ws k ∈ B2.1 ∧ pop5 m2 = 4 then {B2.1} else ∅) := by
      split_ifs <;> simp [hB12]
    have hc' := card_le_card hsub; rw [card_union_of_disjoint hd] at hc'
    unfold qdW; rw [hm1_bit k, hm2_bit k]
    have c1 : b2n (decide (ws k ∈ B1.1) && (pop5 m1 == 4)) = (if ws k ∈ B1.1 ∧ pop5 m1 = 4 then ({B1.1} : S) else ∅).card := by
      by_cases h : ws k ∈ B1.1 ∧ pop5 m1 = 4
      · rw [if_pos h, card_singleton]; simp [h.1, h.2, b2n]
      · rw [if_neg h, card_empty]; simp only [b2n, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; rw [if_neg h]
    have c2' : b2n (decide (ws k ∈ B2.1) && (pop5 m2 == 4)) = (if ws k ∈ B2.1 ∧ pop5 m2 = 4 then ({B2.1} : S) else ∅).card := by
      by_cases h : ws k ∈ B2.1 ∧ pop5 m2 = 4
      · rw [if_pos h, card_singleton]; simp [h.1, h.2, b2n]
      · rw [if_neg h, card_empty]; simp only [b2n, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; rw [if_neg h]
    omega
  have hba_p : ba + p_w ≤ ac A (ws k) := by
    have hpz_sub : pzS ⊆ ai A (ws k) := fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩
    by_cases hk3 : k.1 < 3
    · have hba1 : ba = 1 := if_pos hk3
      have hex_ax : ∃ q0 ∈ ai A (ws k), x ∈ q0.1 := by
        fin_cases k <;> simp at hk3
        · exact ⟨({x, ws 0}, is 0), mem_filter.mpr ⟨hA0, by simp⟩, by simp⟩
        · exact ⟨({x, ws 1}, is 1), mem_filter.mpr ⟨hA1, by simp⟩, by simp⟩
        · exact ⟨({x, ws 2}, is 2), mem_filter.mpr ⟨hA2, by simp⟩, by simp⟩
      obtain ⟨q0, hq0, hxq0⟩ := hex_ax
      have hq0_not : q0 ∉ pzS := fun h => by
        obtain ⟨hqA, _, hwkq, ⟨y, hy⟩⟩ := mem_filter.mp h
        obtain ⟨hyq, hyY⟩ := mem_inter.mp hy
        have hqeq : q0.1 = {x, ws k} := by
          obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q0 hqA).1) hxq0
          rw [hz, (show ws k = x ∨ ws k = z by simpa [hz] using hwkq).resolve_left hwkx]
        rw [hqeq] at hyq; rcases (show y = x ∨ y = ws k by simpa using hyq) with rfl | rfl
        · exact hxY hyY
        · exact hwk_notY hyY
      have hsub : insert q0 pzS ⊆ ai A (ws k) := insert_subset hq0 hpz_sub
      have hc' := card_le_card hsub; rw [card_insert_of_notMem hq0_not] at hc'
      change p_w + 1 ≤ ac A (ws k) at hc'; omega
    · have hba0 : ba = 0 := if_neg hk3
      have := card_le_card hpz_sub; change p_w ≤ ac A (ws k) at this; omega
  have hp_lim : p_w ≤ (if k.1 == 0 then 2 else if csz3 == 1 && 3 ≤ k.1 then 0 else 4) := by
    have hpc_le4 : p_w ≤ (a1a0_F4 M c A x p0).card := by
      refine card_le_card_of_injOn Prod.snd (fun q hq => mem_coe.mpr (mem_filter.mp (mem_coe.mp hq)).2.1) ?_
      intro a ha b hb heq
      have ha' := mem_coe.mp ha; have hb' := mem_coe.mp hb
      by_contra hne
      exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha').1 b (mem_filter.mp hb').1 hne).2 heq)
        (mem_filter.mp ha').2.2.1 (mem_filter.mp hb').2.2.1
    have hF4c : (a1a0_F4 M c A x p0).card = 4 := by
      have hux4 : (used c A x).card = 4 := by
        rw [hux, card_insert_of_notMem (by simp [his_inj.ne (by decide : (0 : Fin 4) ≠ 1), his_inj.ne (by decide : (0 : Fin 4) ≠ 2), his_inj.ne (by decide : (0 : Fin 4) ≠ 3)]),
            card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
            card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
      have hF0 : ((univ : Finset I) \ used c A x).card = 3 := by
        have := card_sdiff_add_card_eq_card (subset_univ (used c A x)); rw [card_univ, Fintype.card_fin, hux4] at this; omega
      have hp0_in : p0.2 ∈ used c A x := by rw [hp0_eq, hux]; simp
      unfold a1a0_F4; rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hp0_in), hF0]
    split_ifs with h0 h34
    · have hk0 : k = 0 := Fin.ext (beq_iff_eq.mp h0); subst hk0
      obtain ⟨f0, hf0_notx, hf0_notw0⟩ := hf0x
      have hsub : pzS.image Prod.snd ⊆ (a1a0_F4 M c A x p0) \ {is 0, f0} := by
        intro col hcol; obtain ⟨q, hq, rfl⟩ := mem_image.mp hcol
        obtain ⟨hqA, hqF4, hw0q, ⟨y, hy⟩⟩ := mem_filter.mp hq
        refine mem_sdiff.mpr ⟨hqF4, ?_⟩
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun heq => ?_, fun heq => hf0_notw0 (mem_union_right _ (mem_pc.mpr ⟨q, hqA, hw0q, heq⟩))⟩
        have hne : q ≠ ({x, ws 0}, is 0) := fun h => by
          subst h; have hy1 := (mem_inter.mp hy).1; rcases (show y = x ∨ y = ws 0 by simpa using hy1) with rfl | rfl
          · exact hxY (mem_inter.mp hy).2
          · exact hwk_notY (mem_inter.mp hy).2
        exact disjoint_left.mp ((hA.2 q hqA _ hA0 hne).2 heq) hw0q (by simp)
      have hsub2 : ({is 0, f0} : Finset I) ⊆ a1a0_F4 M c A x p0 := by
        intro col hcol; rcases (show col = is 0 ∨ col = f0 by simpa using hcol) with rfl | rfl
        · unfold a1a0_F4; rw [hp0_eq]; exact mem_insert_self _ _
        · unfold a1a0_F4; exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hf0_notx⟩)
      have hne0 : is 0 ≠ f0 := fun h => hf0_notx (h ▸ by rw [hux]; simp)
      have hsc := card_sdiff_add_card_eq_card hsub2; rw [hF4c, card_pair hne0] at hsc
      have hinj : (pzS.image Prod.snd).card = p_w := card_image_of_injOn fun a ha b hb heq => by
        by_contra hne; exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne).2 heq)
          (mem_filter.mp ha).2.2.1 (mem_filter.mp hb).2.2.1
      have := card_le_card hsub; omega
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h34
      have hpair := hcsz3_p34 h34.1
      have hk34 : k = 3 ∨ k = 4 := by fin_cases k <;> simp at h34 ⊢
      rcases hk34 with rfl | rfl; exact hpair.1.le; exact hpair.2.le
    · omega
  have hsp := residual_split hA (ws k)
  have hpd9 := pd_le_nine hM (ws k)
  have hdbq := sa0_d_bound_quad hM (ws k)
  have hcap_ge : pd M (ws k) ≤ capW m1 m2 csz3 k.1 := by
    unfold capW; exact le_min hpd9 (by omega)
  have hma1_ge : ac A (ws k) ≤ maxAc1W m1 m2 csz3 k.1 r_w := by
    unfold maxAc1W; omega
  have htdEff_le : tdEffW m1 m2 csz3 badE k.1 p_w r_w ≤ td M (ws k) := by
    unfold tdEffW
    split_ifs with hk12
    · have hk12' : k = 1 ∨ k = 2 := by fin_cases k <;> simp at hk12 ⊢
      let F0 := (univ : Finset I) \ used c A x
      have hF0_3 : F0.card = 3 := by
        have hux4 : (used c A x).card = 4 := by
          rw [hux, card_insert_of_notMem (by simp [his_inj.ne (by decide : (0 : Fin 4) ≠ 1), his_inj.ne (by decide : (0 : Fin 4) ≠ 2), his_inj.ne (by decide : (0 : Fin 4) ≠ 3)]),
              card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
              card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
        have := card_sdiff_add_card_eq_card (subset_univ (used c A x)); rw [card_univ, Fintype.card_fin, hux4] at this; change F0.card + 4 = 7 at this; omega
      have hF0_sub : F0 ⊆ used c A (ws k) := fun f hf => by
        rcases hk12' with rfl | rfl; exact (hF0_12 f (mem_sdiff.mp hf).2).1; exact (hF0_12 f (mem_sdiff.mp hf).2).2
      have hF0_split : (F0 ∩ tc c (ws k)).card + (F0 ∩ pc A (ws k)).card = 3 := by
        have hd : Disjoint (F0 ∩ tc c (ws k)) (F0 ∩ pc A (ws k)) := disjoint_left.mpr fun col h1 h2 => by
          obtain ⟨T, hwkT, hTc⟩ := mem_tc.mp (mem_inter.mp h1).2
          obtain ⟨q, hqA, hwkq, hqc⟩ := mem_pc.mp (mem_inter.mp h2).2
          exact disjoint_left.mp ((hA.1 q hqA).2 T (hTc.trans hqc.symm)) hwkT hwkq
        have hu : (F0 ∩ tc c (ws k)) ∪ (F0 ∩ pc A (ws k)) = F0 := by
          ext col; simp only [mem_union, mem_inter]
          constructor; · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
          · intro hf; rcases mem_union.mp (hF0_sub hf) with ht | hpc; exact Or.inl ⟨hf, ht⟩; exact Or.inr ⟨hf, hpc⟩
        rw [← card_union_of_disjoint hd, hu, hF0_3]
      have hpcF0_le1 : (F0 ∩ pc A (ws k)).card ≤ maxAc1W m1 m2 csz3 k.1 r_w - 1 := by
        have hpc_c : (pc A (ws k)).card = ac A (ws k) := by
          unfold pc; exact card_image_of_injOn fun a ha b hb he => by
            by_contra hn; exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he) (mem_filter.mp ha).2 (mem_filter.mp hb).2
        have hax_mem : (if k = 1 then is 1 else is 2) ∈ pc A (ws k) := by
          rcases hk12' with rfl | rfl
          · simp; exact mem_pc.mpr ⟨_, hA1, by simp, rfl⟩
          · simp; exact mem_pc.mpr ⟨_, hA2, by simp, rfl⟩
        have hax_notF0 : (if k = 1 then is 1 else is 2) ∉ F0 := by
          rcases hk12' with rfl | rfl <;> simp [F0, hux]
        have hsub : insert (if k = 1 then is 1 else is 2) (F0 ∩ pc A (ws k)) ⊆ pc A (ws k) :=
          insert_subset hax_mem inter_subset_right
        have hc' := card_le_card hsub; rw [card_insert_of_notMem (fun h => hax_notF0 (mem_inter.mp h).1), hpc_c] at hc'
        omega
      have hpcF0_le2 : (F0 ∩ pc A (ws k)).card ≤ p_w + freeDegW badE k.1 := by
        let AF0_w := A.filter fun q => q.2 ∈ F0 ∧ ws k ∈ q.1
        have hAF0_c : (F0 ∩ pc A (ws k)).card ≤ AF0_w.card := by
          have hex : ∀ col ∈ F0 ∩ pc A (ws k), ∃ q ∈ AF0_w, q.2 = col := fun col hcol => by
            obtain ⟨q, hqA, hwkq, hqc⟩ := mem_pc.mp (mem_inter.mp hcol).2
            exact ⟨q, mem_filter.mpr ⟨hqA, hqc.symm ▸ (mem_inter.mp hcol).1, hwkq⟩, hqc⟩
          choose fq hfq using hex
          refine card_le_card_of_injOn (fun col => if h : col ∈ F0 ∩ pc A (ws k) then fq col h else ({x, ws 0}, is 0)) ?_ ?_
          · intro col hcol; have h' := mem_coe.mp hcol; simp only [h', dite_true]; exact mem_coe.mpr (hfq col h').1
          · intro a ha b hb heq; have ha' := mem_coe.mp ha; have hb' := mem_coe.mp hb; simp only [ha', hb', dite_true] at heq
            exact (hfq a ha').2.symm.trans (by rw [heq]; exact (hfq b hb').2)
        let AF0_W := AF0_w.filter fun q => (q.1 ∩ W).card = 2
        have hsub_sp : AF0_w ⊆ pzS ∪ AF0_W := fun q hq => by
          obtain ⟨hqA, hqF0, hwkq⟩ := mem_filter.mp hq
          obtain ⟨z, hzw, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
          have hzx : z ≠ x := fun h => (mem_sdiff.mp hqF0).2 (mem_union_right _ (mem_pc.mpr ⟨q, hqA, by simp [hqeq, h], rfl⟩))
          have := hun_V ▸ mem_univ z; simp only [mem_union, mem_insert, hzx, false_or] at this
          rcases this with hzY | hzW
          · exact mem_union_left _ (mem_filter.mpr ⟨hqA, mem_insert_of_mem hqF0, hwkq, ⟨z, mem_inter.mpr ⟨by simp [hqeq], hzY⟩⟩⟩)
          · refine mem_union_right _ (mem_filter.mpr ⟨hq, ?_⟩)
            rw [inter_eq_left.mpr (by rw [hqeq]; intro u hu; rcases (show u = ws k ∨ u = z by simpa using hu) with rfl | rfl <;> assumption),
                pair2 (hA.1 q hqA).1]
        have hAF0W_le : AF0_W.card ≤ freeDegW badE k.1 := by
          let FreeJ : Finset (Fin 5) := univ.filter fun j => j ≠ k ∧ bit badE (edgeIdx k.1 j.1) = false
          have hFree_eq : FreeJ.card = freeDegW badE k.1 := by
            have : FreeJ.card = ∑ j : Fin 5, if j ≠ k ∧ bit badE (edgeIdx k.1 j.1) = false then 1 else 0 := by
              rw [card_eq_sum_ones, sum_filter]
            rw [this, sa0_sum_fin5]; fin_cases k <;> simp [freeDegW, edgeIdx, b2n]
          rw [← hFree_eq]
          have hex_j : ∀ q ∈ AF0_W, ∃ j : Fin 5, j ≠ k ∧ q.1 = {ws k, ws j} ∧ bit badE (edgeIdx k.1 j.1) = false := fun q hq => by
            obtain ⟨hqw, hq2⟩ := mem_filter.mp hq; obtain ⟨hqA, hqF0, hwkq⟩ := mem_filter.mp hqw
            obtain ⟨z, hzw, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
            have hzW : z ∈ W := by
              have hsubW : q.1 ⊆ W := by
                have := eq_of_subset_of_card_le (inter_subset_left (s₁ := q.1) (s₂ := W)) (by rw [hq2, pair2 (hA.1 q hqA).1])
                exact this ▸ inter_subset_right
              exact hsubW (by simp [hqeq])
            have hexj : ∃ j : Fin 5, ws j = z := by rw [hWeq] at hzW; rcases (show z = ws 0 ∨ z = ws 1 ∨ z = ws 2 ∨ z = ws 3 ∨ z = ws 4 by simpa using hzW) with rfl | rfl | rfl | rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩
            obtain ⟨j, rfl⟩ := hexj
            have hjk : j ≠ k := fun h => hzw (congrArg ws h)
            exact ⟨j, hjk, hqeq, hbadE_free k j hjk.symm ⟨q, hqA, (mem_sdiff.mp hqF0).2, hqeq⟩⟩
          choose fj hfj using hex_j
          refine card_le_card_of_injOn (fun q => if h : q ∈ AF0_W then fj q h else 0) ?_ ?_
          · intro q hq; have hq' := mem_coe.mp hq; simp only [hq', dite_true]
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (hfj q hq').1, (hfj q hq').2.2⟩)
          · intro a ha b hb heq; have ha' := mem_coe.mp ha; have hb' := mem_coe.mp hb; simp only [ha', hb', dite_true] at heq
            by_contra hne
            exact (hA.2 a (mem_filter.mp (mem_filter.mp ha').1).1 b (mem_filter.mp (mem_filter.mp hb').1).1 hne).1
              ((hfj a ha').2.1.trans (by rw [heq]; exact (hfj b hb').2.1.symm))
        have := (card_le_card hsub_sp).trans (card_union_le _ _); omega
      have htd_F0 : tdMinW m1 m2 csz3 k.1 + (F0 ∩ tc c (ws k)).card ≤ td M (ws k) := by
        have htc_c : (tc c (ws k)).card = td M (ws k) := by
          rw [← ti_card]; unfold tc; exact card_image_of_injOn fun a ha b hb he => by
            by_contra hn; exact hc a b hn ⟨ws k, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
        let U_tc := (if ws k ∈ B1.1 then ({is 1} : Finset I) else ∅) ∪ (if ws k ∈ B2.1 then {is 2} else ∅) ∪
          (if csz3 = 4 then {is 3} else ∅)
        have hk_lt3 : k.1 < 3 := by rcases hk12' with rfl | rfl <;> decide
        have hU_sub : U_tc ⊆ tc c (ws k) := union_subset (union_subset
          (by split_ifs with h; exact singleton_subset_iff.mpr (mem_tc.mpr ⟨B1, h, hB1c⟩); exact empty_subset _)
          (by split_ifs with h; exact singleton_subset_iff.mpr (mem_tc.mpr ⟨B2, h, hB2c⟩); exact empty_subset _))
          (by split_ifs with h; exact singleton_subset_iff.mpr (hcsz3_4 h k hk_lt3); exact empty_subset _)
        have hd_UF : Disjoint U_tc (F0 ∩ tc c (ws k)) := disjoint_left.mpr fun col h1 h2 => by
          have hnot := (mem_sdiff.mp (mem_inter.mp h2).1).2
          simp only [U_tc, mem_union] at h1
          rcases h1 with (h1 | h2') | h3'
          · split_ifs at h1
            · rw [mem_singleton.mp h1] at hnot; exact hnot (by rw [hux]; simp)
            · simp at h1
          · split_ifs at h2'
            · rw [mem_singleton.mp h2'] at hnot; exact hnot (by rw [hux]; simp)
            · simp at h2'
          · split_ifs at h3'
            · rw [mem_singleton.mp h3'] at hnot; exact hnot (by rw [hux]; simp)
            · simp at h3'
        have hU_card : tdMinW m1 m2 csz3 k.1 = U_tc.card := by
          have hd12 : Disjoint (if ws k ∈ B1.1 then ({is 1} : Finset I) else ∅) (if ws k ∈ B2.1 then {is 2} else ∅) := by
            have hne := his_inj.ne (by decide : (1 : Fin 4) ≠ 2)
            clear * - hne; split_ifs <;> simp [hne]
          have hd123 : Disjoint ((if ws k ∈ B1.1 then ({is 1} : Finset I) else ∅) ∪ (if ws k ∈ B2.1 then {is 2} else ∅)) (if csz3 = 4 then {is 3} else ∅) := by
            have hne13 := his_inj.ne (by decide : (1 : Fin 4) ≠ 3)
            have hne23 := his_inj.ne (by decide : (2 : Fin 4) ≠ 3)
            clear * - hne13 hne23; rw [disjoint_union_left]; constructor <;> (split_ifs <;> simp [hne13, hne23])
          dsimp only [U_tc]; rw [card_union_of_disjoint hd123, card_union_of_disjoint hd12]
          have c1 : b2n (decide (ws k ∈ B1.1)) = (if ws k ∈ B1.1 then ({is 1} : Finset I) else ∅).card := by split_ifs <;> simp [b2n, *]
          have c2' : b2n (decide (ws k ∈ B2.1)) = (if ws k ∈ B2.1 then ({is 2} : Finset I) else ∅).card := by split_ifs <;> simp [b2n, *]
          unfold tdMinW td0W; rw [hm1_bit k, hm2_bit k]
          rcases hk12' with rfl | rfl <;> (by_cases h4 : csz3 = 4 <;> simp [h4, c1, c2'])
        have hc' := card_le_card (union_subset hU_sub (inter_subset_right (s₁ := F0)))
        rw [card_union_of_disjoint hd_UF, htc_c, ← hU_card] at hc'; exact hc'
      have hpcF0_le3 : (F0 ∩ pc A (ws k)).card ≤ 3 := by omega
      exact max_le htdMin_le (by have := le_min hpcF0_le3 (le_min hpcF0_le2 hpcF0_le1); omega)
    · exact htdMin_le
  have hma2_ge : ac A (ws k) ≤ maxAc2W m1 m2 csz3 badE k.1 p_w r_w := by
    unfold maxAc2W; exact le_min hma1_ge (by omega)
  have hpd_le_rma2 : pd M (ws k) ≤ r_w + maxAc2W m1 m2 csz3 badE k.1 p_w r_w := by
    unfold maxAc2W maxAc1W capW; omega
  have hbu_mf : pop3 (buW m1 m2 k.1) + mfW k.1 p_w ≤ (used c A (ws k)).card := by
    let U3 : Finset I := {is 1, is 2, is 3}
    let F4 := a1a0_F4 M c A x p0
    have hdisj_U3F4 : Disjoint U3 F4 := disjoint_left.mpr fun col h1 h2 => by
      simp only [U3, mem_insert, mem_singleton] at h1
      rcases mem_insert.mp h2 with h0 | hF0
      · rw [hp0_eq] at h0; rcases h1 with rfl | rfl | rfl
        · exact his_inj.ne (by decide : (1 : Fin 4) ≠ 0) h0
        · exact his_inj.ne (by decide : (2 : Fin 4) ≠ 0) h0
        · exact his_inj.ne (by decide : (3 : Fin 4) ≠ 0) h0
      · exact (mem_sdiff.mp hF0).2 (by rw [hux]; rcases h1 with rfl | rfl | rfl <;> simp)
    have hU3_ge : pop3 (buW m1 m2 k.1) ≤ (used c A (ws k) ∩ U3).card := by
      have hsub : (if bit (buW m1 m2 k.1) 0 then ({is 1} : Finset I) else ∅) ∪
                  (if bit (buW m1 m2 k.1) 1 then {is 2} else ∅) ∪
                  (if bit (buW m1 m2 k.1) 2 then {is 3} else ∅) ⊆ used c A (ws k) ∩ U3 := by
        intro col hcol; simp only [mem_union] at hcol
        rcases hcol with (h0 | h1) | h2
        · split_ifs at h0 with hb
          · rw [mem_singleton.mp h0]; refine mem_inter.mpr ⟨?_, by simp [U3]⟩
            rcases (sa0_buW_bits m1 m2 k.1 k.isLt).2.1 hb with hk1 | hm1k
            · have hk1' : k = 1 := Fin.ext hk1; subst hk1'
              exact mem_union_right _ (mem_pc.mpr ⟨_, hA1, by simp, rfl⟩)
            · rw [hm1_bit k] at hm1k
              exact mem_union_left _ (mem_tc.mpr ⟨B1, of_decide_eq_true hm1k, hB1c⟩)
          · simp at h0
        · split_ifs at h1 with hb
          · rw [mem_singleton.mp h1]; refine mem_inter.mpr ⟨?_, by simp [U3]⟩
            rcases (sa0_buW_bits m1 m2 k.1 k.isLt).2.2.1 hb with hk2 | hm2k
            · have hk2' : k = 2 := Fin.ext hk2; subst hk2'
              exact mem_union_right _ (mem_pc.mpr ⟨_, hA2, by simp, rfl⟩)
            · rw [hm2_bit k] at hm2k
              exact mem_union_left _ (mem_tc.mpr ⟨B2, of_decide_eq_true hm2k, hB2c⟩)
          · simp at h1
        · split_ifs at h2 with hb
          · rw [mem_singleton.mp h2]; refine mem_inter.mpr ⟨?_, by simp [U3]⟩
            rcases (sa0_buW_bits m1 m2 k.1 k.isLt).2.2.2 hb with hk3 | hk4
            · have hk3' : k = 3 := Fin.ext hk3; subst hk3'
              exact mem_union_left _ (mem_tc.mpr ⟨T0, by rw [hT0]; simp, hT0c⟩)
            · have hk4' : k = 4 := Fin.ext hk4; subst hk4'
              exact mem_union_left _ (mem_tc.mpr ⟨T0, by rw [hT0]; simp, hT0c⟩)
          · simp at h2
      have hd1 : Disjoint (if bit (buW m1 m2 k.1) 0 then ({is 1} : Finset I) else ∅) (if bit (buW m1 m2 k.1) 1 then {is 2} else ∅) := by
        split_ifs <;> simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2)]
      have hd2 : Disjoint ((if bit (buW m1 m2 k.1) 0 then ({is 1} : Finset I) else ∅) ∪ (if bit (buW m1 m2 k.1) 1 then {is 2} else ∅)) (if bit (buW m1 m2 k.1) 2 then {is 3} else ∅) := by
        rw [disjoint_union_left]; constructor <;> (split_ifs <;> simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 3), his_inj.ne (by decide : (2 : Fin 4) ≠ 3)])
      have hc' := card_le_card hsub; rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc'
      have hpop3 : ∀ x < 8, pop3 x = b2n (bit x 0) + b2n (bit x 1) + b2n (bit x 2) := by decide
      rw [hpop3 (buW m1 m2 k.1) (sa0_buW_bits m1 m2 k.1 k.isLt).1]
      have c0 : b2n (bit (buW m1 m2 k.1) 0) = (if bit (buW m1 m2 k.1) 0 = true then ({is 1} : Finset I) else ∅).card := by cases bit (buW m1 m2 k.1) 0 <;> simp [b2n]
      have c1 : b2n (bit (buW m1 m2 k.1) 1) = (if bit (buW m1 m2 k.1) 1 = true then ({is 2} : Finset I) else ∅).card := by cases bit (buW m1 m2 k.1) 1 <;> simp [b2n]
      have c2' : b2n (bit (buW m1 m2 k.1) 2) = (if bit (buW m1 m2 k.1) 2 = true then ({is 3} : Finset I) else ∅).card := by cases bit (buW m1 m2 k.1) 2 <;> simp [b2n]
      rw [c0, c1, c2']; exact hc'
    have hF4_ge : mfW k.1 p_w ≤ (used c A (ws k) ∩ F4).card := by
      have hp_in_F4 : p_w ≤ (used c A (ws k) ∩ F4).card := by
        have hsub : pzS.image Prod.snd ⊆ used c A (ws k) ∩ F4 := fun col hcol => by
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hcol
          exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨q, (mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1, rfl⟩), (mem_filter.mp hq).2.1⟩
        have hinj : (pzS.image Prod.snd).card = p_w := card_image_of_injOn fun a ha b hb heq => by
          by_contra hn; exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 heq) (mem_filter.mp ha).2.2.1 (mem_filter.mp hb).2.2.1
        rw [← hinj]; exact card_le_card hsub
      unfold mfW; dsimp only
      by_cases hk0 : k = 0
      · subst hk0; simp
        have hsub : insert (is 0) (pzS.image Prod.snd) ⊆ used c A (ws 0) ∩ F4 :=
          insert_subset (mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨_, hA0, by simp, rfl⟩), by unfold F4 a1a0_F4; rw [hp0_eq]; exact mem_insert_self _ _⟩)
            (fun col hcol => by obtain ⟨q, hq, rfl⟩ := mem_image.mp hcol; exact mem_inter.mpr ⟨mem_union_right _ (mem_pc.mpr ⟨q, (mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1, rfl⟩), (mem_filter.mp hq).2.1⟩)
        have hnot0 : is 0 ∉ pzS.image Prod.snd := fun h => by
          obtain ⟨q, hq, hqc⟩ := mem_image.mp h; obtain ⟨hqA, _, hw0q, ⟨y, hy⟩⟩ := mem_filter.mp hq
          have hne : q ≠ ({x, ws 0}, is 0) := fun heq => by
            subst heq; have hy1 := (mem_inter.mp hy).1; rcases (show y = x ∨ y = ws 0 by simpa using hy1) with rfl | rfl
            · exact hxY (mem_inter.mp hy).2
            · exact hwk_notY (mem_inter.mp hy).2
          exact disjoint_left.mp ((hA.2 q hqA _ hA0 hne).2 hqc) hw0q (by simp)
        have hinj : (pzS.image Prod.snd).card = p_w := card_image_of_injOn fun a ha b hb heq => by
          by_contra hn; exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 heq) (mem_filter.mp ha).2.2.1 (mem_filter.mp hb).2.2.1
        have hc' := card_le_card hsub; rw [card_insert_of_notMem hnot0, hinj] at hc'; omega
      · have hk0b : (k.1 == 0) = false := beq_false_of_ne (fun h => hk0 (Fin.ext h))
        simp only [hk0b, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        split_ifs with hk12
        · have hk12' : k = 1 ∨ k = 2 := by clear * - hk12; fin_cases k <;> simp at hk12 ⊢
          have h3 : 3 ≤ (used c A (ws k) ∩ F4).card := by
            have hsub : (univ : Finset I) \ used c A x ⊆ used c A (ws k) ∩ F4 := fun f hf =>
              mem_inter.mpr ⟨by rcases hk12' with rfl | rfl; exact (hF0_12 f (mem_sdiff.mp hf).2).1; exact (hF0_12 f (mem_sdiff.mp hf).2).2,
                             mem_insert_of_mem hf⟩
            have hux4 : (used c A x).card = 4 := by
              rw [hux, card_insert_of_notMem (by simp [his_inj.ne (by decide : (0 : Fin 4) ≠ 1), his_inj.ne (by decide : (0 : Fin 4) ≠ 2), his_inj.ne (by decide : (0 : Fin 4) ≠ 3)]),
                  card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
                  card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
            have hF0_3 : ((univ : Finset I) \ used c A x).card = 3 := by
              have := card_sdiff_add_card_eq_card (subset_univ (used c A x)); rw [card_univ, Fintype.card_fin, hux4] at this; omega
            rw [← hF0_3]; exact card_le_card hsub
          rw [maxN_eq]; exact max_le hp_in_F4 h3
        · exact hp_in_F4
    have hd : Disjoint (used c A (ws k) ∩ U3) (used c A (ws k) ∩ F4) := disjoint_left.mpr fun col h1 h2 =>
      disjoint_left.mp hdisj_U3F4 (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have hle := card_le_card (union_subset inter_subset_left inter_subset_left : (used c A (ws k) ∩ U3) ∪ (used c A (ws k) ∩ F4) ⊆ used c A (ws k))
    rw [card_union_of_disjoint hd] at hle; omega
  have huc := used_card hc hA (ws k)
  have hru10 := rdeg_add_used_le_ten hM hc hA (ws k)
  have hacMin_le : acMinW m1 m2 csz3 k.1 p_w r_w ≤ ac A (ws k) := by
    unfold acMinW; exact max_le hba_p (by omega)
  have huHi0_ge : (used c A (ws k)).card ≤ uHi0W m1 m2 csz3 badE k.1 p_w r_w := by
    unfold uHi0W
    have hu7 : (used c A (ws k)).card ≤ 7 := (card_le_univ _).trans (by simp [I])
    have hu_maxF : (used c A (ws k)).card ≤ (if k.1 == 0 then 3 else 4) + 3 := by
      split_ifs with h0
      · have hk0 : k = 0 := Fin.ext (beq_iff_eq.mp h0); subst hk0
        obtain ⟨f0, _, hf0_notw0⟩ := hf0x
        have hsub : used c A (ws 0) ⊆ (univ : Finset I).erase f0 := fun col hcol => mem_erase.mpr ⟨fun h => hf0_notw0 (h ▸ hcol), mem_univ _⟩
        have hc' := card_le_card hsub; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc'; omega
      · omega
    exact le_min hu7 (le_min (by omega) (le_min hu_maxF (by omega)))
  have hokW : okW m1 m2 csz3 ew badE k.1 p_w r_w = true := by
    unfold okW; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_lim
    have hr_lo : (if 0 < p_w then max (degW ew k.1) 5 else degW ew k.1) ≤ r_w := by
      dsimp only [r_w]; split_ifs with hp
      · exact max_le (by omega) (hswap5 k hp)
      · exact le_rfl
    have hr_hi : r_w ≤ (if 0 < p_w then min 6 (min (capW m1 m2 csz3 k.1 - ba - p_w) (degW ew k.1 + 6 - p_w - uYW m1 m2 k.1)) else min (degW ew k.1) (capW m1 m2 csz3 k.1 - ba)) := by
      dsimp only [r_w]; split_ifs with hp
      · exact le_min (hr6 (ws k)) (le_min (by omega) (by omega))
      · exact le_min le_rfl (by omega)
    have h8 : 3 ≤ k.1 ∨ 8 ≤ 11 + r_w + maxAc1W m1 m2 csz3 k.1 r_w - qdW m1 m2 k.1 := by
      have hqd2 : qdW m1 m2 k.1 ≤ 2 := by
        unfold qdW
        have hb (b : Bool) : b2n b ≤ 1 := by cases b <;> decide
        have := hb (bit m1 k.1 && (pop5 m1 == 4))
        have := hb (bit m2 k.1 && (pop5 m2 == 4))
        omega
      exact Or.inr (by omega)
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hp_lim, by omega⟩, hr_lo⟩, hr_hi⟩, h8⟩, by omega⟩, by omega⟩, hacMin_le.trans hma2_ge⟩, hbu_mf.trans huHi0_ge⟩
  refine ⟨hrw_le, hdeg_le, hnw_le, fun hp => ⟨if_pos hp, by dsimp only [r_w]; rw [if_pos hp]; omega⟩,
    hokW, hma2_ge, hacMin_le, huHi0_ge, hpd_le_rma2, ?_, ?_, htdEff_le, hqd_le, hY_disj6, hba_p, hbu_mf⟩
  · unfold pdTotW; omega
  · unfold ruTotW; omega
lemma subA0_e0_canon (hDp : DpA0E0Ok) (hG1 : G1) (hG2 : G2) (hG3 : G3) (hG4 : G4)
    {m1 m2 : Nat} (hm1 : m1 < 32) (hm2 : m2 < 32)
    (hb1 : bit m1 1 = false) (hb2 : bit m2 2 = false)
    (h34_1 : pop5 (and5 m1 24) ≤ 1) (h34_2 : pop5 (and5 m2 24) ≤ 1)
    (hp1 : pop5 m1 ≤ 4) (hp2 : pop5 m2 ≤ 4) (h12 : pop5 (and5 m1 m2) ≤ 1)
    (hle : pop5 m1 ≤ pop5 m2) (h4_1 : bit m1 4 = false) :
    checkPairV7 m1 m2 = false := by
  have hc := dpA0E0Ok_canon65 hDp
  unfold checkCanon65 at hc
  have h1 := allUp_true (x := m1) hc (by omega) (by omega)
  have h2 := allUp_true (x := m2) h1 (by omega) (by omega)
  have hcond : (bit m1 1 == false && bit m2 2 == false && Nat.ble (pop5 (and5 m1 24)) 1 &&
      Nat.ble (pop5 (and5 m2 24)) 1 && Nat.ble (pop5 m1) 4 && Nat.ble (pop5 m2) 4 &&
      Nat.ble (pop5 (and5 m1 m2)) 1 && Nat.ble (pop5 m1) (pop5 m2) && bit m1 4 == false) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hb1, hb2⟩, h34_1⟩, h34_2⟩, hp1⟩, hp2⟩, h12⟩, hle⟩, h4_1⟩
  rw [if_pos hcond] at h2
  obtain ⟨⟨a, b⟩, hmem, heq⟩ := List.any_eq_true.mp h2
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨rfl, rfl⟩
  simp only [canon65List, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hG1.1
  · exact hG1.2.1
  · exact hG1.2.2.1
  · exact hG1.2.2.2.1
  · exact hG1.2.2.2.2.1
  · exact hG1.2.2.2.2.2.1
  · exact hG1.2.2.2.2.2.2.1
  · exact hG1.2.2.2.2.2.2.2.1
  · exact hG1.2.2.2.2.2.2.2.2.1
  · exact hG1.2.2.2.2.2.2.2.2.2.1
  · exact hG1.2.2.2.2.2.2.2.2.2.2.1
  · exact hG1.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG1.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · exact hG2.1
  · exact hG2.2.1
  · exact hG2.2.2.1
  · exact hG2.2.2.2.1
  · exact hG2.2.2.2.2.1
  · exact hG2.2.2.2.2.2.1
  · exact hG2.2.2.2.2.2.2.1
  · exact hG2.2.2.2.2.2.2.2.1
  · exact hG2.2.2.2.2.2.2.2.2.1
  · exact hG2.2.2.2.2.2.2.2.2.2.1
  · exact hG2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · exact hG3.1
  · exact hG3.2.1
  · exact hG3.2.2.1
  · exact hG3.2.2.2.1
  · exact hG3.2.2.2.2.1
  · exact hG3.2.2.2.2.2.1
  · exact hG3.2.2.2.2.2.2.1
  · exact hG3.2.2.2.2.2.2.2.1
  · exact hG3.2.2.2.2.2.2.2.2.1
  · exact hG3.2.2.2.2.2.2.2.2.2.1
  · exact hG3.2.2.2.2.2.2.2.2.2.2.1
  · exact hG3.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG3.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · exact hG4.1
  · exact hG4.2.1
  · exact hG4.2.2.1
  · exact hG4.2.2.2.1
  · exact hG4.2.2.2.2.1
  · exact hG4.2.2.2.2.2.1
  · exact hG4.2.2.2.2.2.2.1
  · exact hG4.2.2.2.2.2.2.2.1
  · exact hG4.2.2.2.2.2.2.2.2.1
  · exact hG4.2.2.2.2.2.2.2.2.2.1
  · exact hG4.2.2.2.2.2.2.2.2.2.2.1
  · exact hG4.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG4.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hG4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma buildEOpts_mem_of_okW {m1 m2 csz3 ew badE w pz rd : Nat}
    (hw5 : w < 5) (hok : okW m1 m2 csz3 ew badE w pz rd = true) :
    let fdW := if w == 1 || w == 2 then freeDegW badE w else 0
    let bp := pop3 (buW m1 m2 w)
    let td0 := td0W m1 m2 w
    let tdM := tdMinW m1 m2 csz3 w
    let qd := qdW m1 m2 w
    let uY := uYW m1 m2 w
    let ew_w := degW ew w
    let cap := minN 9 (11 - 2 * tdM - qd)
    let ba := if Nat.blt w 3 then 1 else 0
    let maxF := if w == 0 then 3 else 4
    let ma := minN (9 - rd) (cap - rd)
    let tde := if w == 1 || w == 2 then tdM + (3 - minN 3 (minN (pz + fdW) (ma - 1))) else tdM
    let ma2 := minN ma (11 - rd - 2 * tde - qd)
    let mf := mfW w pz
    let uMin := bp + mf
    let na := maxN (ba + pz) (2 * uMin + rd + qd - 11)
    let uh := minN 7 (minN (10 - rd) (minN (maxF + 3) ((11 - rd - qd + ma2) / 2)))
    let nw := rd - ew_w
    let freeY := 6 - (nw + pz + uY)
    let cEx := canExtraV w rd na pz ma2 td0 tdM qd fdW
    let pdT := rd + na + nw + pz
    let nv := nw + (if rd == 5 then pz else 0)
    (EOpt.mk pz rd nw pdT (rd + uMin + nw) (rd + na + 2 * nw) (pdT + 16 - 4 * pz) (pdT + 12 - 3 * pz) (pdT + 24 - 6 * pz) uh mf ma2 na ((11 + rd + ma2 - qd) / 2) (rd + ma2) freeY cEx nv : EOpt) ∈
      buildEOpts w csz3 ew_w fdW bp td0 tdM qd uY := by
  intro fdW bp td0 tdM qd uY ew_w cap ba maxF ma tde ma2 mf uMin na uh nw freeY cEx pdT nv
  unfold okW at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpLim, huYp⟩, hrLo⟩, hrHi⟩, h3w⟩, h11⟩, hbapz⟩, hna_le⟩, huMin_le⟩ := hok
  have hcap_eq : cap = capW m1 m2 csz3 w := by unfold capW; dsimp only [cap, tdM, qd]; rw [minN_eq]
  have hba_eq : ba = (if w < 3 then 1 else 0) := by dsimp only [ba]; by_cases h : w < 3 <;> simp [Nat.blt_eq, h]
  have hma_eq : ma = maxAc1W m1 m2 csz3 w rd := by unfold maxAc1W; dsimp only [ma]; rw [minN_eq, hcap_eq]
  have htde_eq : tde = tdEffW m1 m2 csz3 badE w pz rd := by
    unfold tdEffW; dsimp only [tde, fdW, tdM]
    by_cases h12 : (w == 1 || w == 2) = true
    · rw [if_pos h12, if_pos h12, if_pos h12]; simp only [minN_eq, hma_eq]; omega
    · rw [if_neg h12, if_neg h12]
  have hma2_eq : ma2 = maxAc2W m1 m2 csz3 badE w pz rd := by
    unfold maxAc2W; dsimp only [ma2, qd]; rw [minN_eq, hma_eq, htde_eq]
  have hna_eq : na = acMinW m1 m2 csz3 w pz rd := by
    unfold acMinW; dsimp only [na, uMin, bp, mf, qd]; rw [maxN_eq, hba_eq]
  have huh_eq : uh = uHi0W m1 m2 csz3 badE w pz rd := by
    unfold uHi0W; dsimp only [uh, maxF, qd]; simp only [minN_eq, hma2_eq]
  apply buildEOpts_mem
  · by_cases hw0 : w == 0
    · simp only [hw0, ↓reduceIte] at hpLim ⊢; exact hpLim
    · simp only [hw0, Bool.false_eq_true, ↓reduceIte] at hpLim ⊢
      by_cases hc : csz3 == 1
      · simp only [hc, Bool.true_and] at hpLim ⊢
        by_cases h3 : 3 ≤ w <;> simp only [h3, Nat.ble_eq, decide_true, decide_false, ↓reduceIte] at hpLim ⊢ <;> exact hpLim
      · simp only [hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpLim ⊢; exact hpLim
  · exact huYp
  · by_cases hp0 : 0 < pz
    · right
      rw [if_pos hp0] at hrLo hrHi
      refine ⟨hp0, by omega, by rw [maxN_eq]; exact hrLo, ?_⟩
      simp only [minN_eq]
      have hc' : min 9 (11 - 2 * tdM - qd) = capW m1 m2 csz3 w := by rw [← minN_eq]; exact hcap_eq
      have hb' : (if Nat.blt w 3 = true then 1 else 0) = if w < 3 then 1 else 0 := hba_eq
      rw [hc', hb']; exact hrHi
    · left
      rw [if_neg hp0] at hrLo hrHi
      refine ⟨by omega, by omega, ?_⟩
      change ew_w ≤ cap - ba
      rw [hcap_eq, hba_eq]; omega
  · intro hw3
    rcases h3w with hge3 | h8
    · omega
    · simp only [minN_eq]; rw [show min 9 (11 - 2 * tdM - qd) = capW m1 m2 csz3 w from hcap_eq.symm ▸ (by dsimp only [cap]; rw [minN_eq])]
      simpa [maxAc1W] using h8
  · dsimp only
    change rd + ba + pz + 2 * tde + qd ≤ 11
    rw [hba_eq, htde_eq]; exact h11
  · dsimp only
    change ba + pz ≤ ma2 ∧ na ≤ ma2 ∧ uMin ≤ uh ∧ (rd - ew_w) + pz + uY ≤ 6
    refine ⟨by rw [hba_eq, hma2_eq]; exact hbapz,
            by rw [hna_eq, hma2_eq]; exact hna_le,
            by rw [huh_eq]; exact huMin_le, ?_⟩
    by_cases hp0 : 0 < pz
    · rw [if_pos hp0] at hrLo hrHi; omega
    · rw [if_neg hp0] at hrLo hrHi; omega
lemma subA0_canExtraV_of_extra {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {Y W : B} (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (hdisj_YW : Disjoint Y W)
    (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    (hF0_12 : ∀ f : I, f ∉ used c A x → f ∈ used c A (ws 1) ∧ f ∈ used c A (ws 2))
    (hA0 : (({x, ws 0} : B), is 0) ∈ A) (hA1 : (({x, ws 1} : B), is 1) ∈ A) (hA2 : (({x, ws 2} : B), is 2) ∈ A)
    {B1 B2 T0 : ↑(Triples M)} (hT0 : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    (hB1c : c B1 = is 1) (hB2c : c B2 = is 2)
    {m1 m2 csz3 badE : Nat}
    (hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    (hbadE_free : ∀ a b : Fin 5, a ≠ b →
      (∃ q ∈ A, q.2 ∉ used c A x ∧ q.1 = {ws a, ws b}) → bit badE (edgeIdx a.1 b.1) = false)
    {k : Fin 5} {rd acv pz ma tdM qd : Nat}
    (hrd : rd ≤ rdeg M A (ws k)) (hac : acv ≤ ac A (ws k)) (hma : ac A (ws k) ≤ ma)
    (hpz : pz = (A.filter fun q => q.2 ∈ a1a0_F4 M c A x ({x, ws 0}, is 0) ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card)
    (htdM : tdM ≤ td M (ws k)) (hqd : qd ≤ (M.filter fun b => b.card = 4 ∧ ws k ∈ b).card)
    {T : ↑(Triples M)} (hTk : ws k ∈ T.1) (hTU3 : c T = is 1 ∨ c T = is 2 ∨ c T = is 3)
    (hTne : T ≠ B1 ∧ T ≠ B2 ∧ T ≠ T0) :
    let fd := if k.1 == 1 || k.1 == 2 then freeDegW badE k.1 else 0
    canExtraV k.1 rd acv pz ma (td0W m1 m2 k.1) tdM qd fd = true := by
  intro fd
  have hwkW : ws k ∈ W := by rw [hWeq]; fin_cases k <;> simp
  have hwkx : ws k ≠ x := fun h => hxW (h ▸ hwkW)
  have hdb := sa0_d_bound_quad hM (ws k)
  have hsp := residual_split hA (ws k)
  have hT_noF0 : ∀ T' : ↑(Triples M), c T' ∉ used c A x → T' ≠ T := fun T' hnf heq => by
    subst heq; rw [hux] at hnf
    rcases hTU3 with h | h | h <;> exact hnf (by rw [h]; simp)
  have htd0_plus1 : td0W m1 m2 k.1 + 1 ≤ td M (ws k) := by
    let S0 : Finset ↑(Triples M) :=
      (if ws k ∈ T0.1 then {T0} else ∅) ∪ (if ws k ∈ B1.1 then {B1} else ∅) ∪ (if ws k ∈ B2.1 then {B2} else ∅)
    have hT0neB1 : T0 ≠ B1 := fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 1) (hT0c.symm.trans (h ▸ hB1c))
    have hT0neB2 : T0 ≠ B2 := fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 2) (hT0c.symm.trans (h ▸ hB2c))
    have hB1neB2 : B1 ≠ B2 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hB1c.symm.trans (h ▸ hB2c))
    have hS0_sub : insert T S0 ⊆ ti (M := M) (ws k) := fun Z hZ => by
      rw [mem_insert] at hZ; rcases hZ with rfl | hZ
      · exact mem_filter.mpr ⟨mem_attach _ _, hTk⟩
      · rcases mem_union.mp hZ with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · split_ifs at h0 with hc0; rw [mem_singleton.mp h0]; exact mem_filter.mpr ⟨mem_attach _ _, hc0⟩; simp at h0
          · split_ifs at h1 with hc1; rw [mem_singleton.mp h1]; exact mem_filter.mpr ⟨mem_attach _ _, hc1⟩; simp at h1
        · split_ifs at h2 with hc2; rw [mem_singleton.mp h2]; exact mem_filter.mpr ⟨mem_attach _ _, hc2⟩; simp at h2
    have hTnS0 : T ∉ S0 := fun h => by
      rcases mem_union.mp h with h01 | h2
      · rcases mem_union.mp h01 with h0 | h1
        · split_ifs at h0; exact hTne.2.2 (mem_singleton.mp h0); simp at h0
        · split_ifs at h1; exact hTne.1 (mem_singleton.mp h1); simp at h1
      · split_ifs at h2; exact hTne.2.1 (mem_singleton.mp h2); simp at h2
    have hS0_c : S0.card = td0W m1 m2 k.1 := by
      have hd01 : Disjoint (if ws k ∈ T0.1 then ({T0} : Finset _) else ∅) (if ws k ∈ B1.1 then {B1} else ∅) := by
        split_ifs <;> simp [hT0neB1]
      have hd012 : Disjoint ((if ws k ∈ T0.1 then ({T0} : Finset _) else ∅) ∪ (if ws k ∈ B1.1 then {B1} else ∅))
          (if ws k ∈ B2.1 then {B2} else ∅) := by
        refine disjoint_union_left.mpr ⟨?_, ?_⟩ <;> split_ifs <;> simp [hT0neB2, hB1neB2]
      dsimp only [S0]; rw [card_union_of_disjoint hd012, card_union_of_disjoint hd01]
      unfold td0W
      have h0 : (if ws k ∈ T0.1 then ({T0} : Finset ↑(Triples M)) else ∅).card = if Nat.ble 3 k.1 then 1 else 0 := by
        have hall : ∀ i : Fin 5, ws i ≠ x := fun i h => hxW (h ▸ by rw [hWeq]; fin_cases i <;> simp)
        rw [hT0]; fin_cases k <;> simp [hws_inj.eq_iff, hall, Nat.ble_eq]
      have h1 : (if ws k ∈ B1.1 then ({B1} : Finset ↑(Triples M)) else ∅).card = b2n (bit m1 k.1) := by
        rw [hm1_bit k]; by_cases h : ws k ∈ B1.1 <;> simp [h, b2n]
      have h2 : (if ws k ∈ B2.1 then ({B2} : Finset ↑(Triples M)) else ∅).card = b2n (bit m2 k.1) := by
        rw [hm2_bit k]; by_cases h : ws k ∈ B2.1 <;> simp [h, b2n]
      rw [h0, h1, h2]
    have hle := card_le_card hS0_sub
    rw [card_insert_of_notMem hTnS0, hS0_c, ti_card] at hle; omega
  unfold canExtraV
  by_cases h12 : (k.1 == 1 || k.1 == 2) = true
  · rw [if_pos h12]
    dsimp only [fd]; rw [if_pos h12]
    let F0 : Finset I := univ \ used c A x
    have hF0_c : F0.card = 3 := by
      have hux_c : (used c A x).card = 4 := by
        rw [hux, card_insert_of_notMem (by simp [his_inj.ne]), card_insert_of_notMem (by simp [his_inj.ne]),
            card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hux_c]
    let AF0 := A.filter fun q => q.2 ∈ F0 ∧ ws k ∈ q.1
    let TF0 := (ti (M := M) (ws k)).filter fun Z => c Z ∈ F0
    have hcovF0 : F0 ⊆ AF0.image Prod.snd ∪ TF0.image c := fun f hf => by
      have hnf : f ∉ used c A x := (mem_sdiff.mp hf).2
      have hfk : f ∈ used c A (ws k) := by
        rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
        · have hk1 : k = 1 := Fin.ext (beq_iff_eq.mp h1); subst hk1; exact (hF0_12 f hnf).1
        · have hk2 : k = 2 := Fin.ext (beq_iff_eq.mp h2); subst hk2; exact (hF0_12 f hnf).2
      rcases mem_union.mp hfk with htc | hpc
      · obtain ⟨Z, hZk, hZc⟩ := mem_tc.mp htc
        exact mem_union_right _ (mem_image.mpr ⟨Z, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hZk⟩, hZc.symm ▸ hf⟩, hZc⟩)
      · obtain ⟨q, hqA, hqk, hqc⟩ := mem_pc.mp hpc
        exact mem_union_left _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨hqA, hqc.symm ▸ hf, hqk⟩, hqc⟩)
    have h3_le : 3 ≤ AF0.card + TF0.card := by
      rw [← hF0_c]
      exact (card_le_card hcovF0).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    have h1_AF0 : 1 + AF0.card ≤ ac A (ws k) := by
      let qx : Entry := if k = 1 then ({x, ws 1}, is 1) else ({x, ws 2}, is 2)
      have hqx_ai : qx ∈ ai A (ws k) := by
        rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
        · have hk1 : k = 1 := Fin.ext (beq_iff_eq.mp h1); subst hk1; exact mem_filter.mpr ⟨hA1, by simp [qx]⟩
        · have hk2 : k = 2 := Fin.ext (beq_iff_eq.mp h2); subst hk2; exact mem_filter.mpr ⟨hA2, by simp [qx]⟩
      have hqx_n : qx ∉ AF0 := fun h => by
        have h2 := (mem_sdiff.mp (mem_filter.mp h).2.1).2
        rcases Bool.or_eq_true_iff.mp h12 with h1 | h2'
        · have hk1 : k = 1 := Fin.ext (beq_iff_eq.mp h1); subst hk1; exact h2 (by rw [hux]; simp [qx])
        · have hk2 : k = 2 := Fin.ext (beq_iff_eq.mp h2'); subst hk2; exact h2 (by rw [hux]; simp [qx])
      have hsub : insert qx AF0 ⊆ ai A (ws k) := insert_subset hqx_ai fun q hq =>
        mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
      have := card_le_card hsub; rw [card_insert_of_notMem hqx_n] at this; unfold ac; omega
    have hAF0_le_pz_fd : AF0.card ≤ pz + freeDegW badE k.1 := by
      let AF0_Y := AF0.filter fun q => (q.1 ∩ Y).Nonempty
      let AF0_W := AF0.filter fun q => ¬ (q.1 ∩ Y).Nonempty
      have hAF0_sp : AF0.card = AF0_Y.card + AF0_W.card := (card_filter_add_card_filter_not _).symm
      have hY_le : AF0_Y.card ≤ pz := by
        rw [hpz]; apply card_le_card; intro q hq
        obtain ⟨hqF, hqY⟩ := mem_filter.mp hq; obtain ⟨hqA, hqF0, hqk⟩ := mem_filter.mp hqF
        exact mem_filter.mpr ⟨hqA, mem_insert_of_mem hqF0, hqk, hqY⟩
      have hW_le : AF0_W.card ≤ freeDegW badE k.1 := by
        let Js : Finset (Fin 5) := univ.filter fun j => j ≠ k ∧ bit badE (edgeIdx k.1 j.1) = false
        have hJs_eq : Js.card = freeDegW badE k.1 := by
          rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_five]
          rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
          · have hk1 : k = 1 := Fin.ext (beq_iff_eq.mp h1); subst hk1
            unfold freeDegW; simp [edgeIdx, b2n]
          · have hk2 : k = 2 := Fin.ext (beq_iff_eq.mp h2); subst hk2
            unfold freeDegW; simp [edgeIdx, b2n]
        rw [← hJs_eq]
        have hother : ∀ q ∈ AF0_W, ∃ j ∈ Js, q.1 = {ws k, ws j} := fun q hq => by
          obtain ⟨hqF, hnoY⟩ := mem_filter.mp hq; obtain ⟨hqA, hqF0, hqk⟩ := mem_filter.mp hqF
          obtain ⟨z, hzk, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) hqk
          have hzx : z ≠ x := fun h => (mem_sdiff.mp hqF0).2 (mem_union_right _ (mem_pc.mpr ⟨q, hqA, by rw [hqeq, ← h]; simp, rfl⟩))
          have hzW : z ∈ W := by
            have := hun_V ▸ mem_univ z; simp only [mem_union, mem_insert, hzx, false_or] at this
            rcases this with hzY | hzW
            · exact absurd ⟨z, mem_inter.mpr ⟨by rw [hqeq]; simp, hzY⟩⟩ hnoY
            · exact hzW
          rw [hWeq] at hzW
          have hexj : ∃ j : Fin 5, ws j = z := by
            rcases (show z = ws 0 ∨ z = ws 1 ∨ z = ws 2 ∨ z = ws 3 ∨ z = ws 4 by simpa using hzW) with rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
            · exact ⟨4, rfl⟩
          obtain ⟨j, hjz⟩ := hexj
          have hjk : j ≠ k := fun h => hzk (hjz.symm.trans (congrArg ws h))
          refine ⟨j, mem_filter.mpr ⟨mem_univ j, hjk, hbadE_free k j hjk.symm ⟨q, hqA, (mem_sdiff.mp hqF0).2, hjz ▸ hqeq⟩⟩, hjz ▸ hqeq⟩
        choose f hf_mem hf_eq using hother
        have hinj : ∀ q1 (h1 : q1 ∈ AF0_W) q2 (h2 : q2 ∈ AF0_W), f q1 h1 = f q2 h2 → q1 = q2 := fun q1 h1 q2 h2 heq => by
          by_contra hne
          have hq12 : q1.1 = q2.1 := (hf_eq q1 h1).trans ((congrArg (fun j => ({ws k, ws j} : B)) heq).trans (hf_eq q2 h2).symm)
          exact (hA.2 q1 (mem_filter.mp (mem_filter.mp h1).1).1 q2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).1 hq12
        exact card_le_card_of_injOn (fun q => if h : q ∈ AF0_W then f q h else 0)
          (fun q hq => by
            have hq' : q ∈ AF0_W := Finset.mem_coe.mp hq
            exact Finset.mem_coe.mpr (by simp only [hq', ↓reduceDIte]; exact hf_mem q hq'))
          (fun q1 h1 q2 h2 heq => by
            have h1' : q1 ∈ AF0_W := Finset.mem_coe.mp h1
            have h2' : q2 ∈ AF0_W := Finset.mem_coe.mp h2
            simp only [h1', h2', ↓reduceDIte] at heq; exact hinj q1 h1' q2 h2' heq)
      omega
    have hAF0_le3 : AF0.card ≤ 3 := by
      rw [← hF0_c]
      have hinj : Set.InjOn Prod.snd (AF0 : Set Entry) := fun q1 h1 q2 h2 heq => by
        by_contra hne
        exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2 heq)
          (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
      rw [← card_image_of_injOn hinj]
      exact card_le_card fun f hf => by obtain ⟨q, hq, rfl⟩ := mem_image.mp hf; exact (mem_filter.mp hq).2.1
    have htd_TF0 : td0W m1 m2 k.1 + TF0.card + 1 ≤ td M (ws k) := by
      let S0 : Finset ↑(Triples M) :=
        (if ws k ∈ T0.1 then {T0} else ∅) ∪ (if ws k ∈ B1.1 then {B1} else ∅) ∪ (if ws k ∈ B2.1 then {B2} else ∅)
      have hS0_sub : insert T S0 ⊆ ti (M := M) (ws k) := fun Z hZ => by
        rw [mem_insert] at hZ; rcases hZ with rfl | hZ
        · exact mem_filter.mpr ⟨mem_attach _ _, hTk⟩
        · rcases mem_union.mp hZ with h01 | h2
          · rcases mem_union.mp h01 with h0 | h1
            · split_ifs at h0 with hc0; rw [mem_singleton.mp h0]; exact mem_filter.mpr ⟨mem_attach _ _, hc0⟩; simp at h0
            · split_ifs at h1 with hc1; rw [mem_singleton.mp h1]; exact mem_filter.mpr ⟨mem_attach _ _, hc1⟩; simp at h1
          · split_ifs at h2 with hc2; rw [mem_singleton.mp h2]; exact mem_filter.mpr ⟨mem_attach _ _, hc2⟩; simp at h2
      have hdisj_TS : Disjoint (insert T S0) TF0 := disjoint_left.mpr fun Z h1 h2 => by
        have hZF0 : c Z ∉ used c A x := (mem_sdiff.mp (mem_filter.mp h2).2).2
        rw [mem_insert] at h1; rcases h1 with rfl | h1
        · exact hT_noF0 Z hZF0 rfl
        · rcases mem_union.mp h1 with h01 | h2'
          · rcases mem_union.mp h01 with h0 | h1'
            · split_ifs at h0; rw [mem_singleton.mp h0, hT0c] at hZF0; exact hZF0 (by rw [hux]; simp); simp at h0
            · split_ifs at h1'; rw [mem_singleton.mp h1', hB1c] at hZF0; exact hZF0 (by rw [hux]; simp); simp at h1'
          · split_ifs at h2'; rw [mem_singleton.mp h2', hB2c] at hZF0; exact hZF0 (by rw [hux]; simp); simp at h2'
      have hTnS0 : T ∉ S0 := fun h => by
        rcases mem_union.mp h with h01 | h2
        · rcases mem_union.mp h01 with h0 | h1
          · split_ifs at h0; exact hTne.2.2 (mem_singleton.mp h0); simp at h0
          · split_ifs at h1; exact hTne.1 (mem_singleton.mp h1); simp at h1
        · split_ifs at h2; exact hTne.2.1 (mem_singleton.mp h2); simp at h2
      have hT0neB1 : T0 ≠ B1 := fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 1) (hT0c.symm.trans (h ▸ hB1c))
      have hT0neB2 : T0 ≠ B2 := fun h => his_inj.ne (by decide : (3 : Fin 4) ≠ 2) (hT0c.symm.trans (h ▸ hB2c))
      have hB1neB2 : B1 ≠ B2 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hB1c.symm.trans (h ▸ hB2c))
      have hS0_c : S0.card = td0W m1 m2 k.1 := by
        have hd01 : Disjoint (if ws k ∈ T0.1 then ({T0} : Finset _) else ∅) (if ws k ∈ B1.1 then {B1} else ∅) := by split_ifs <;> simp [hT0neB1]
        have hd012 : Disjoint ((if ws k ∈ T0.1 then ({T0} : Finset _) else ∅) ∪ (if ws k ∈ B1.1 then {B1} else ∅))
            (if ws k ∈ B2.1 then {B2} else ∅) := by
          refine disjoint_union_left.mpr ⟨?_, ?_⟩ <;> split_ifs <;> simp [hT0neB2, hB1neB2]
        dsimp only [S0]; rw [card_union_of_disjoint hd012, card_union_of_disjoint hd01]; unfold td0W
        have h0 : (if ws k ∈ T0.1 then ({T0} : Finset ↑(Triples M)) else ∅).card = if Nat.ble 3 k.1 then 1 else 0 := by
          have hall : ∀ i : Fin 5, ws i ≠ x := fun i h => hxW (h ▸ by rw [hWeq]; fin_cases i <;> simp)
          rw [hT0]; fin_cases k <;> simp [hws_inj.eq_iff, hall, Nat.ble_eq]
        have h1 : (if ws k ∈ B1.1 then ({B1} : Finset ↑(Triples M)) else ∅).card = b2n (bit m1 k.1) := by
          rw [hm1_bit k]; by_cases h : ws k ∈ B1.1 <;> simp [h, b2n]
        have h2 : (if ws k ∈ B2.1 then ({B2} : Finset ↑(Triples M)) else ∅).card = b2n (bit m2 k.1) := by
          rw [hm2_bit k]; by_cases h : ws k ∈ B2.1 <;> simp [h, b2n]
        rw [h0, h1, h2]
      have hle := card_le_card (union_subset hS0_sub (filter_subset (fun Z : ↑(Triples M) => c Z ∈ F0) _))
      rw [card_union_of_disjoint hdisj_TS, card_insert_of_notMem hTnS0, hS0_c, ti_card] at hle; omega
    simp only [Nat.ble_eq, minN_eq, maxN_eq]
    omega
  · rw [if_neg h12]
    simp only [Nat.ble_eq, maxN_eq]; omega
lemma buW_lt8 (m1 m2 w : Nat) : buW m1 m2 w < 8 := by
  have hor : ∀ a b : Nat, a < 8 → b < 8 → or3 a b < 8 := by
    intro a b ha hb; unfold or3; have := sa0_bit_mk3 (bit a 0 || bit b 0) (bit a 1 || bit b 1) (bit a 2 || bit b 2); exact this.1
  have hbase : (match w with | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 4 | _ => 0) < 8 := by
    match w with
    | 0 | 1 | 2 | 3 | 4 => decide
    | _ + 5 => show 0 < 8; decide
  unfold buW; dsimp only
  split_ifs
  · exact hor _ _ (hor _ _ hbase (by decide)) (by decide)
  · exact hor _ _ hbase (by decide)
  · exact hor _ _ hbase (by decide)
  · exact hbase
lemma pop3_eq_bits (x : Nat) (hx : x < 8) :
    pop3 x = b2n (bit x 0) + b2n (bit x 1) + b2n (bit x 2) := by
  interval_cases x <;> decide
lemma sub3_of_bits_a0 {a b : Nat}
    (h0 : bit a 0 = true → bit b 0 = true)
    (h1 : bit a 1 = true → bit b 1 = true)
    (h2 : bit a 2 = true → bit b 2 = true) : sub3 a b = true := by
  unfold sub3; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases h : bit a 0
    · exact Or.inl rfl
    · exact Or.inr (h0 h)
  · cases h : bit a 1
    · exact Or.inl rfl
    · exact Or.inr (h1 h)
  · cases h : bit a 2
    · exact Or.inl rfl
    · exact Or.inr (h2 h)
lemma bit_buW_iff (m1 m2 : Nat) (k : Fin 5) (j : Fin 3) :
    bit (buW m1 m2 k.1) j.1 = true ↔
      (j = 0 ∧ (k = 1 ∨ bit m1 k.1 = true)) ∨
      (j = 1 ∧ (k = 2 ∨ bit m2 k.1 = true)) ∨
      (j = 2 ∧ (k = 3 ∨ k = 4)) := by
  have hor_b : ∀ x y : Nat, ∀ i < 3, bit (or3 x y) i = (bit x i || bit y i) := by
    intro x y i hi; unfold or3
    have hb := sa0_bit_mk3 (bit x 0 || bit y 0) (bit x 1 || bit y 1) (bit x 2 || bit y 2)
    interval_cases i; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2
  rcases k with ⟨k, hk⟩; rcases j with ⟨j, hj⟩
  unfold buW; dsimp only
  interval_cases k <;> interval_cases j <;>
    (cases h1 : bit m1 _ <;> cases h2 : bit m2 _ <;>
      simp [h1, h2, Fin.ext_iff] <;> decide)
lemma bit_soloColMaskV_false (badE b0 b1 b2 b3 b4 : Nat) (k m : Fin 5) (j : Fin 3)
    (hmk : m ≠ k) (hbe : bit badE (edgeIdx k.1 m.1) = false)
    (hbk : bit (match k.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) j.1 = false)
    (hbm : bit (match m.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) j.1 = false) :
    bit (soloColMaskV badE b0 b1 b2 b3 b4 k.1) j.1 = false := by
  have hmk_v : m.1 ≠ k.1 := fun h => hmk (Fin.ext h)
  rcases k with ⟨kv, hkv⟩; rcases m with ⟨mv, hmv⟩; rcases j with ⟨jv, hjv⟩
  dsimp only at hmk_v hbe hbk hbm ⊢
  unfold soloColMaskV; dsimp only
  interval_cases jv
  · rw [(sa0_bit_mk3 _ _ _).2.1]; interval_cases kv <;> interval_cases mv <;>
      first | exact absurd rfl hmk_v | (simp only [] at hbk hbm; simp [hbk, hbm, hbe])
  · rw [(sa0_bit_mk3 _ _ _).2.2.1]; interval_cases kv <;> interval_cases mv <;>
      first | exact absurd rfl hmk_v | (simp only [] at hbk hbm; simp [hbk, hbm, hbe])
  · rw [(sa0_bit_mk3 _ _ _).2.2.2]; interval_cases kv <;> interval_cases mv <;>
      first | exact absurd rfl hmk_v | (simp only [] at hbk hbm; simp [hbk, hbm, hbe])
lemma subA0_u_local {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i) {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hYeq : Y = nb (remaining M A) x) (hYcard : Y.card = 6) (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    (hf0x : ∃ f0 : I, f0 ∉ used c A x ∧ f0 ∉ used c A (ws 0))
    (hF0_12 : ∀ f : I, f ∉ used c A x → f ∈ used c A (ws 1) ∧ f ∈ used c A (ws 2))
    (hA0 : (({x, ws 0} : B), is 0) ∈ A) (hA1 : (({x, ws 1} : B), is 1) ∈ A) (hA2 : (({x, ws 2} : B), is 2) ∈ A)
    {B1 B2 T0 : ↑(Triples M)} (hT0 : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    (hB1c : c B1 = is 1) (hB2c : c B2 = is 2)
    (hT0_only_x : ∀ T : ↑(Triples M), x ∈ T.1 → T = T0)
    {m1 m2 csz3 ew badE b0 b1 csz2 : Nat}
    (hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    (hm1_pop : pop5 m1 = (B1.1 ∩ W).card) (hm2_pop : pop5 m2 = (B2.1 ∩ W).card)
    (hcsz2_def : csz2 = b0 + b1 * 2 + (if Nat.ble 2 csz3 then 4 else 0))
    (hb0_01 : b0 = 0 ∨ b0 = 1) (hb1_01 : b1 = 0 ∨ b1 = 1)
    (hb0_eq1 : b0 = 0 → csz c (is 1) = 1) (hb1_eq1 : b1 = 0 → csz c (is 2) = 1)
    (hcsz3_eq : csz3 = csz c (is 3))
    (hbadE_free : ∀ a b : Fin 5, a ≠ b →
      (∃ q ∈ A, q.2 ∉ used c A x ∧ q.1 = {ws a, ws b}) → bit badE (edgeIdx a.1 b.1) = false)
    (hbadE_U3 : ∀ a b : Fin 5, a ≠ b →
      (∃ q ∈ A, q.2 ∈ ({is 1, is 2, is 3} : Finset I) ∧ q.1 = {ws a, ws b}) → bit badE (edgeIdx a.1 b.1) = false)
    (hew_deg : ∀ k : Fin 5, degW ew k.1 = (nb (remaining M A) (ws k) ∩ W).card)
    (k : Fin 5) {o : EOpt}
    (hp_eq : (EOpt.p o) = (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card)
    (hr_le : (EOpt.r o) ≤ rdeg M A (ws k)) (hnw_le : (EOpt.nw o) ≤ (nb (remaining M A) (ws k) ∩ Y).card)
    (hfreeY_eq : (EOpt.freeY o) = 6 - ((EOpt.nw o) + (EOpt.p o) + uYW m1 m2 k.1))
    (hma_ge : ac A (ws k) ≤ (EOpt.ma o))
    (hmf_eq : (EOpt.mf o) = mfW k.1 (EOpt.p o))
    (htdM_le : tdMinW m1 m2 csz3 k.1 ≤ td M (ws k))
    (hqd_le : qdW m1 m2 k.1 ≤ (M.filter fun b => b.card = 4 ∧ ws k ∈ b).card)
    (hF4_mf : (EOpt.mf o) ≤ (used c A (ws k) ∩ a1a0_F4 M c A x p0).card)
    (huHi : (used c A (ws k)).card ≤ uHi0W m1 m2 csz3 badE k.1 (EOpt.p o) (EOpt.r o)) :
    let u := b2n (decide (is 1 ∈ used c A (ws k))) + b2n (decide (is 2 ∈ used c A (ws k))) * 2 + b2n (decide (is 3 ∈ used c A (ws k))) * 4
    let bu := buW m1 m2 k.1
    let ba := if Nat.blt k.1 3 then 1 else 0
    let maxF := if k.1 == 0 then 3 else 4
    let newB := diff3 u bu
    let fu := diff3 newB csz2
    let forcedA := pop3 fu
    let na := maxN (ba + (EOpt.p o) + forcedA) (2 * (pop3 u + (EOpt.mf o)) + (EOpt.r o) + qdW m1 m2 k.1 - 11)
    let uh := minN 7 (minN (10 - (EOpt.r o)) (minN (maxF + pop3 u) ((11 - (EOpt.r o) - qdW m1 m2 k.1 + (EOpt.ma o)) / 2)))
    let remA := (EOpt.ma o) - ba - (EOpt.p o) - forcedA
    let fIn := if remA == 0 then and3 newB csz2 else 0
    let fd := if k.1 == 1 || k.1 == 2 then freeDegW badE k.1 else 0
    let solo := soloColMaskV badE (buW m1 m2 0) (buW m1 m2 1) (buW m1 m2 2) (buW m1 m2 3) (buW m1 m2 4) k.1
    u < 8 ∧ sub3 bu u = true ∧ pop3 (and3 fu solo) ≤ (EOpt.freeY o) ∧
    na ≤ ac A (ws k) ∧ (used c A (ws k)).card ≤ uh ∧ pop3 u + (EOpt.mf o) ≤ (used c A (ws k)).card ∧
    (fIn ≠ 0 → canExtraV k.1 (EOpt.r o) na (EOpt.p o) (EOpt.ma o) (td0W m1 m2 k.1) (tdMinW m1 m2 csz3 k.1) (qdW m1 m2 k.1) fd = true) ∧
    (∀ j : Fin 3, bit fIn j.1 = true → ∃ T ∈ cblk c (is ⟨j.1 + 1, by omega⟩), T ≠ B1 ∧ T ≠ B2 ∧ T ≠ T0 ∧ ws k ∈ T.1) ∧
    (∀ j : Fin 3, bit fu j.1 = true → ∃ q ∈ A, q.2 = is ⟨j.1 + 1, by omega⟩ ∧ ws k ∈ q.1 ∧ x ∉ q.1) := by
  intro u bu ba maxF newB fu forcedA na uh remA fIn fd solo
  have hwkW : ws k ∈ W := by rw [hWeq]; fin_cases k <;> simp
  have hwkx : ws k ≠ x := fun h => hxW (h ▸ hwkW)
  have hu_mk := sa0_bit_mk3 (decide (is 1 ∈ used c A (ws k))) (decide (is 2 ∈ used c A (ws k))) (decide (is 3 ∈ used c A (ws k)))
  have hu_lt : u < 8 := hu_mk.1
  have hu_b : ∀ j : Fin 3, bit u j.1 = decide (is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k)) := fun j => by
    fin_cases j; exact hu_mk.2.1; exact hu_mk.2.2.1; exact hu_mk.2.2.2
  have hcsz2_b : ∀ j : Fin 3, bit csz2 j.1 = false → csz c (is ⟨j.1 + 1, by omega⟩) = 1 := fun j hj => by
    have hmk : bit csz2 0 = (b0 == 1) ∧ bit csz2 1 = (b1 == 1) ∧ bit csz2 2 = Nat.ble 2 csz3 := by
      rw [hcsz2_def]
      rcases hb0_01 with rfl | rfl <;> rcases hb1_01 with rfl | rfl <;>
        (cases h2 : Nat.ble 2 csz3 <;> simp [bit, pow2, h2])
    fin_cases j
    · rw [show bit csz2 0 = (b0 == 1) from hmk.1] at hj
      exact hb0_eq1 (by rcases hb0_01 with rfl | rfl; rfl; simp at hj)
    · rw [show bit csz2 1 = (b1 == 1) from hmk.2.1] at hj
      exact hb1_eq1 (by rcases hb1_01 with rfl | rfl; rfl; simp at hj)
    · rw [show bit csz2 2 = Nat.ble 2 csz3 from hmk.2.2] at hj
      have h1 := hpos (is 3); rw [← hcsz3_eq] at h1
      have hlt : csz3 < 2 := by
        by_contra hge; push_neg at hge; rw [Nat.ble_eq.mpr hge] at hj; exact Bool.false_ne_true hj.symm
      change csz c (is 3) = 1; rw [← hcsz3_eq]; omega
  have hsub : sub3 bu u = true := by
    apply sub3_of_bits_a0
    · intro h
      have h' := (bit_buW_iff m1 m2 k 0).mp h
      rw [show bit u 0 = decide (is 1 ∈ used c A (ws k)) from hu_b 0, decide_eq_true_eq]
      rcases h' with ⟨_, rfl | hm⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact mem_union_right _ (mem_pc.mpr ⟨_, hA1, by simp, rfl⟩)
      · exact mem_union_left _ (mem_tc.mpr ⟨B1, decide_eq_true_eq.mp ((hm1_bit k).symm.trans hm), hB1c⟩)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
    · intro h
      have h' := (bit_buW_iff m1 m2 k 1).mp h
      rw [show bit u 1 = decide (is 2 ∈ used c A (ws k)) from hu_b 1, decide_eq_true_eq]
      rcases h' with ⟨h0, _⟩ | ⟨_, rfl | hm⟩ | ⟨h0, _⟩
      · exact absurd h0 (by decide)
      · exact mem_union_right _ (mem_pc.mpr ⟨_, hA2, by simp, rfl⟩)
      · exact mem_union_left _ (mem_tc.mpr ⟨B2, decide_eq_true_eq.mp ((hm2_bit k).symm.trans hm), hB2c⟩)
      · exact absurd h0 (by decide)
    · intro h
      have h' := (bit_buW_iff m1 m2 k 2).mp h
      rw [show bit u 2 = decide (is 3 ∈ used c A (ws k)) from hu_b 2, decide_eq_true_eq]
      rcases h' with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl | rfl⟩
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact mem_union_left _ (mem_tc.mpr ⟨T0, by rw [hT0]; simp, hT0c⟩)
      · exact mem_union_left _ (mem_tc.mpr ⟨T0, by rw [hT0]; simp, hT0c⟩)
  have hdiff_b : ∀ a b : Nat, ∀ j : Fin 3, bit (diff3 a b) j.1 = (bit a j.1 && !bit b j.1) := fun a b j => by
    unfold diff3
    have hb := sa0_bit_mk3 (bit a 0 && !bit b 0) (bit a 1 && !bit b 1) (bit a 2 && !bit b 2)
    fin_cases j; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2
  have hand_b : ∀ a b : Nat, ∀ j : Fin 3, bit (and3 a b) j.1 = (bit a j.1 && bit b j.1) := fun a b j => by
    unfold and3
    have hb := sa0_bit_mk3 (bit a 0 && bit b 0) (bit a 1 && bit b 1) (bit a 2 && bit b 2)
    fin_cases j; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2
  have hnewB_cases : ∀ j : Fin 3, bit newB j.1 = true →
      (∃ T ∈ cblk c (is ⟨j.1 + 1, by omega⟩), T ≠ B1 ∧ T ≠ B2 ∧ T ≠ T0 ∧ ws k ∈ T.1) ∨
      (∃ q ∈ A, q.2 = is ⟨j.1 + 1, by omega⟩ ∧ ws k ∈ q.1 ∧ x ∉ q.1) := fun j hj => by
    dsimp only [newB] at hj; rw [hdiff_b u bu j, Bool.and_eq_true, Bool.not_eq_true'] at hj
    have hin : is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k) := decide_eq_true_eq.mp ((hu_b j).symm.trans hj.1)
    have hnbu : ¬ (bit bu j.1 = true) := by rw [hj.2]; decide
    rcases mem_union.mp hin with htc | hpc
    · obtain ⟨T, hTk, hTc⟩ := mem_tc.mp htc
      left; refine ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTc⟩, ?_, ?_, ?_, hTk⟩
      · intro heq; subst heq
        have hj0 : j = 0 := Fin.ext (by
          have := his_inj (hTc.symm.trans hB1c); have := congrArg Fin.val this; simp at this; omega)
        subst hj0; exact hnbu ((bit_buW_iff m1 m2 k 0).mpr (Or.inl ⟨rfl, Or.inr ((hm1_bit k).trans (decide_eq_true hTk))⟩))
      · intro heq; subst heq
        have hj1 : j = 1 := Fin.ext (by
          have := his_inj (hTc.symm.trans hB2c); have := congrArg Fin.val this; simp at this; omega)
        subst hj1; exact hnbu ((bit_buW_iff m1 m2 k 1).mpr (Or.inr (Or.inl ⟨rfl, Or.inr ((hm2_bit k).trans (decide_eq_true hTk))⟩)))
      · intro heq; subst heq
        have hj2 : j = 2 := Fin.ext (by
          have := his_inj (hTc.symm.trans hT0c); have := congrArg Fin.val this; simp at this; omega)
        subst hj2
        rw [hT0] at hTk
        rcases (show ws k = x ∨ ws k = ws 3 ∨ ws k = ws 4 by simpa using hTk) with h | h | h
        · exact hwkx h
        · exact hnbu ((bit_buW_iff m1 m2 k 2).mpr (Or.inr (Or.inr ⟨rfl, Or.inl (hws_inj h)⟩)))
        · exact hnbu ((bit_buW_iff m1 m2 k 2).mpr (Or.inr (Or.inr ⟨rfl, Or.inr (hws_inj h)⟩)))
    · obtain ⟨q, hqA, hqk, hqc⟩ := mem_pc.mp hpc
      right; refine ⟨q, hqA, hqc, hqk, fun hxq => ?_⟩
      fin_cases j
      · have hq1 : q = ({x, ws 1}, is 1) := by
          by_contra hne; exact disjoint_left.mp ((hA.2 q hqA _ hA1 hne).2 hqc) hxq (by simp)
        rw [hq1] at hqk; simp only [mem_insert, mem_singleton] at hqk
        rcases hqk with h | h; exact hwkx h
        exact hnbu ((bit_buW_iff m1 m2 k 0).mpr (Or.inl ⟨rfl, Or.inl (hws_inj h)⟩))
      · have hq2 : q = ({x, ws 2}, is 2) := by
          by_contra hne; exact disjoint_left.mp ((hA.2 q hqA _ hA2 hne).2 hqc) hxq (by simp)
        rw [hq2] at hqk; simp only [mem_insert, mem_singleton] at hqk
        rcases hqk with h | h; exact hwkx h
        exact hnbu ((bit_buW_iff m1 m2 k 1).mpr (Or.inr (Or.inl ⟨rfl, Or.inl (hws_inj h)⟩)))
      · exact disjoint_left.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) (by rw [hT0]; simp) hxq
  have hfu_pair : ∀ j : Fin 3, bit fu j.1 = true → ∃ q ∈ A, q.2 = is ⟨j.1 + 1, by omega⟩ ∧ ws k ∈ q.1 ∧ x ∉ q.1 := fun j hj => by
    dsimp only [fu] at hj; rw [hdiff_b newB csz2 j, Bool.and_eq_true, Bool.not_eq_true'] at hj
    have hc1 := hcsz2_b j hj.2
    rcases hnewB_cases j hj.1 with ⟨T, hTm, hne1, hne2, hne0, _⟩ | hpair
    · exfalso
      obtain ⟨Z, hZ⟩ := card_eq_one.mp hc1
      have hTZ : T = Z := mem_singleton.mp (hZ ▸ hTm)
      fin_cases j
      · exact hne1 (hTZ.trans (mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hB1c⟩)).symm)
      · exact hne2 (hTZ.trans (mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hB2c⟩)).symm)
      · exact hne0 (hTZ.trans (mem_singleton.mp (hZ ▸ mem_filter.mpr ⟨mem_attach _ _, hT0c⟩)).symm)
    · exact hpair
  let F4 := a1a0_F4 M c A x p0
  let U3 : Finset I := {is 1, is 2, is 3}
  have hdisj_FU : Disjoint F4 U3 := disjoint_left.mpr fun col hF hU => by
    unfold F4 a1a0_F4 at hF; rw [hp0_eq] at hF
    rcases mem_insert.mp hF with rfl | hF0
    · simp only [U3, mem_insert, mem_singleton] at hU; rcases hU with h | h | h <;> exact his_inj.ne (by decide) h
    · exact (mem_sdiff.mp hF0).2 (by rw [hux]; simp only [U3, mem_insert, mem_singleton] at hU; rcases hU with rfl | rfl | rfl <;> simp)
  have hpop_u : pop3 u = (used c A (ws k) ∩ U3).card := by
    have heq : used c A (ws k) ∩ U3 = U3.filter (fun col => col ∈ used c A (ws k)) := by ext col; simp [and_comm]
    rw [heq, card_eq_sum_ones, sum_filter]
    simp only [U3, sum_insert (show is 1 ∉ ({is 2, is 3} : Finset I) by simp [his_inj.eq_iff]),
        sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
    rw [pop3_eq_bits u hu_lt,
        show bit u 0 = decide (is 1 ∈ used c A (ws k)) from hu_b 0,
        show bit u 1 = decide (is 2 ∈ used c A (ws k)) from hu_b 1,
        show bit u 2 = decide (is 3 ∈ used c A (ws k)) from hu_b 2]
    have h1 (p : Prop) [Decidable p] : b2n (decide p) = if p then 1 else 0 := by by_cases hp : p <;> simp [b2n, hp]
    rw [h1, h1, h1]; omega
  have hused_ge : pop3 u + (EOpt.mf o) ≤ (used c A (ws k)).card := by
    have hd : Disjoint (used c A (ws k) ∩ U3) (used c A (ws k) ∩ F4) :=
      Disjoint.mono inter_subset_right inter_subset_right hdisj_FU.symm
    have hle := card_le_card (union_subset (inter_subset_left (s₁ := used c A (ws k)) (s₂ := U3)) (inter_subset_left (s₁ := used c A (ws k)) (s₂ := F4)))
    rw [card_union_of_disjoint hd, ← hpop_u] at hle; dsimp only [F4] at hle; omega
  let pzS := A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
  let fuS := A.filter fun q => q.2 ∈ U3 ∧ ws k ∈ q.1 ∧ x ∉ q.1 ∧ ∃ j : Fin 3, q.2 = is ⟨j.1 + 1, by omega⟩ ∧ bit fu j.1 = true
  have hfuS_ge : forcedA ≤ fuS.card := by
    let Js : Finset (Fin 3) := univ.filter fun j => bit fu j.1 = true
    have hJs_eq : Js.card = forcedA := by
      have hfu_lt : fu < 8 := (sa0_bit_mk3 _ _ _).1
      rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_three]
      dsimp only [forcedA]; rw [pop3_eq_bits fu hfu_lt]
      have h1 (b : Bool) : b2n b = if b = true then 1 else 0 := by cases b <;> decide
      rw [h1, h1, h1]; rfl
    rw [← hJs_eq]
    have hcol_sub : Js.image (fun j : Fin 3 => is ⟨j.1 + 1, by omega⟩) ⊆ fuS.image Prod.snd := fun col hcol => by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol
      have hbj : bit fu j.1 = true := (mem_filter.mp hj).2
      obtain ⟨q, hqA, hqc, hqk, hqx⟩ := hfu_pair j hbj
      refine mem_image.mpr ⟨q, mem_filter.mpr ⟨hqA, ?_, hqk, hqx, j, hqc, hbj⟩, hqc⟩
      rw [hqc]; fin_cases j <;> simp [U3]
    have hinj : Set.InjOn (fun j : Fin 3 => is ⟨j.1 + 1, by omega⟩) (Js : Set (Fin 3)) := fun j1 _ j2 _ heq => by
      have := congrArg Fin.val (his_inj heq); simp at this; exact Fin.ext (by omega)
    rw [← card_image_of_injOn hinj]; exact (card_le_card hcol_sub).trans card_image_le
  have hpzS_sub : pzS ⊆ ai A (ws k) := fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩
  have hfuS_sub : fuS ⊆ ai A (ws k) := fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩
  have hd_pz_fu : Disjoint pzS fuS := disjoint_left.mpr fun q h1 h2 =>
    disjoint_left.mp hdisj_FU (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
  have hba_ac : ba + (EOpt.p o) + forcedA ≤ ac A (ws k) := by
    by_cases hk3 : k.1 < 3
    · have hba1 : ba = 1 := by dsimp only [ba]; simp [Nat.blt_eq, hk3]
      let qx : Entry := if k = 0 then ({x, ws 0}, is 0) else if k = 1 then ({x, ws 1}, is 1) else ({x, ws 2}, is 2)
      have hqx_ai : qx ∈ ai A (ws k) := by
        fin_cases k
        · exact mem_filter.mpr ⟨hA0, by simp [qx]⟩
        · exact mem_filter.mpr ⟨hA1, by simp [qx]⟩
        · exact mem_filter.mpr ⟨hA2, by simp [qx]⟩
        · simp at hk3
        · simp at hk3
      have hqx_x : x ∈ qx.1 := by fin_cases k <;> simp [qx]
      have hqx_npz : qx ∉ pzS := fun h => by
        obtain ⟨y, hy⟩ := (mem_filter.mp h).2.2.2
        have hyq := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
        have h2 : y = x ∨ y = ws k := by
          fin_cases k
          · simp [qx] at hyq; exact hyq
          · simp [qx] at hyq; exact hyq
          · simp [qx] at hyq; exact hyq
          · simp at hk3
          · simp at hk3
        rcases h2 with rfl | rfl; exact hxY hyY; exact disjoint_left.mp hdisj_YW hyY hwkW
      have hqx_nfu : qx ∉ fuS := fun h => (mem_filter.mp h).2.2.2.1 hqx_x
      have hle := card_le_card (insert_subset hqx_ai (union_subset hpzS_sub hfuS_sub))
      rw [card_insert_of_notMem (by simp [hqx_npz, hqx_nfu]), card_union_of_disjoint hd_pz_fu] at hle
      have hpc : pzS.card = (EOpt.p o) := hp_eq.symm
      unfold ac; omega
    · have hba0 : ba = 0 := by dsimp only [ba]; simp [Nat.blt_eq, hk3]
      have hle := card_le_card (union_subset hpzS_sub hfuS_sub)
      rw [card_union_of_disjoint hd_pz_fu] at hle
      have hpc : pzS.card = (EOpt.p o) := hp_eq.symm
      unfold ac; omega
  have hdb := sa0_d_bound_quad hM (ws k)
  have huc := used_card hc hA (ws k)
  have hsp := residual_split hA (ws k)
  have hna_le : na ≤ ac A (ws k) := by dsimp only [na]; unfold maxN; split_ifs <;> omega
  have hused_le_uh : (used c A (ws k)).card ≤ uh := by
    have h7_10 : (used c A (ws k)).card ≤ 7 ∧ (used c A (ws k)).card ≤ 10 - (EOpt.r o) := by
      unfold uHi0W at huHi; simp only [minN_eq] at huHi; omega
    have h7 : (used c A (ws k)).card ≤ 7 := h7_10.1
    have h10 : (used c A (ws k)).card ≤ 10 - (EOpt.r o) := h7_10.2
    have hmaxF : (used c A (ws k)).card ≤ maxF + pop3 u := by
      have hU3_compl : (used c A (ws k) \ U3).card ≤ maxF := by
        have hsub_F4 : used c A (ws k) \ U3 ⊆ F4 := fun col hcol => by
          have hnU := (mem_sdiff.mp hcol).2
          unfold F4 a1a0_F4; rw [hp0_eq]
          by_cases hx : col ∈ used c A x
          · rw [hux] at hx
            rcases (show col = is 0 ∨ col = is 1 ∨ col = is 2 ∨ col = is 3 by simpa using hx) with rfl | rfl | rfl | rfl
            · exact mem_insert_self _ _
            · exact absurd (by simp [U3]) hnU
            · exact absurd (by simp [U3]) hnU
            · exact absurd (by simp [U3]) hnU
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hx⟩)
        have hF4_4 : F4.card = 4 := by
          unfold F4 a1a0_F4; rw [hp0_eq]
          have hux_c : (used c A x).card = 4 := by
            rw [hux, card_insert_of_notMem (by simp [his_inj.eq_iff]), card_insert_of_notMem (by simp [his_inj.eq_iff]),
                card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
          rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 (by rw [hux]; simp)),
              card_sdiff, inter_univ, card_univ, Fintype.card_fin, hux_c]
        by_cases hk0 : (k.1 == 0) = true
        · dsimp only [maxF]; rw [if_pos hk0]
          have hk0' : k = 0 := Fin.ext (beq_iff_eq.mp hk0); subst hk0'
          obtain ⟨f0, hf0_nx, hf0_nw0⟩ := hf0x
          have hf0_F4 : f0 ∈ F4 := by unfold F4 a1a0_F4; exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hf0_nx⟩)
          have hsub' : used c A (ws 0) \ U3 ⊆ F4.erase f0 := fun col hcol =>
            mem_erase.mpr ⟨fun heq => hf0_nw0 (heq ▸ (mem_sdiff.mp hcol).1), hsub_F4 hcol⟩
          have := card_le_card hsub'; rw [card_erase_of_mem hf0_F4, hF4_4] at this; exact this
        · dsimp only [maxF]; rw [if_neg hk0]; exact (card_le_card hsub_F4).trans hF4_4.le
      have hsp_u := card_sdiff_add_card_inter (used c A (ws k)) U3
      rw [← hpop_u] at hsp_u; omega
    dsimp only [uh]; simp only [minN_eq]; omega
  have hsolo_le : pop3 (and3 fu solo) ≤ (EOpt.freeY o) := by
    let Js : Finset (Fin 3) := univ.filter fun j => bit (and3 fu solo) j.1 = true
    have hJs_eq : Js.card = pop3 (and3 fu solo) := by
      have hand_lt : and3 fu solo < 8 := (sa0_bit_mk3 _ _ _).1
      rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_three, pop3_eq_bits _ hand_lt]
      have h1 (b : Bool) : b2n b = if b = true then 1 else 0 := by cases b <;> decide
      rw [h1, h1, h1]; rfl
    have hY_ex : ∀ j ∈ Js, ∃ y ∈ Y, ∃ q ∈ A, q.2 = is ⟨j.1 + 1, by omega⟩ ∧ q.1 = {ws k, y} := fun j hj => by
      have hbj := (mem_filter.mp hj).2
      rw [hand_b fu solo j, Bool.and_eq_true] at hbj
      obtain ⟨q, hqA, hqc, hqk, hqx⟩ := hfu_pair j hbj.1
      obtain ⟨z, hzk, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) hqk
      have hzx : z ≠ x := fun h => hqx (by rw [hqeq, ← h]; simp)
      have hzY : z ∈ Y := by
        have := hun_V ▸ mem_univ z; simp only [mem_union, mem_insert, hzx, false_or] at this
        rcases this with hzY | hzW
        · exact hzY
        · exfalso
          rw [hWeq] at hzW
          have hexm : ∃ m : Fin 5, ws m = z := by
            rcases (show z = ws 0 ∨ z = ws 1 ∨ z = ws 2 ∨ z = ws 3 ∨ z = ws 4 by simpa using hzW) with rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
            · exact ⟨4, rfl⟩
          obtain ⟨m, hmz⟩ := hexm
          have hmk : m ≠ k := fun h => hzk (hmz.symm.trans (congrArg ws h))
          have hbe : bit badE (edgeIdx k.1 m.1) = false :=
            hbadE_U3 k m hmk.symm ⟨q, hqA, by rw [hqc]; fin_cases j <;> simp, hmz ▸ hqeq⟩
          have hnbu_m : bit (buW m1 m2 m.1) j.1 = false := by
            cases hbm : bit (buW m1 m2 m.1) j.1; rfl; exfalso
            have hm' := (bit_buW_iff m1 m2 m j).mp hbm
            have hqm : ws m ∈ q.1 := by rw [hqeq, hmz]; simp
            rcases hm' with ⟨rfl, rfl | hm1⟩ | ⟨rfl, rfl | hm2⟩ | ⟨rfl, rfl | rfl⟩
            · have hq1 : q = ({x, ws 1}, is 1) := by by_contra hne; exact disjoint_left.mp ((hA.2 q hqA _ hA1 hne).2 hqc) hqm (by simp)
              exact hqx (by rw [hq1]; simp)
            · exact disjoint_left.mp ((hA.1 q hqA).2 B1 (hB1c.trans hqc.symm)) (decide_eq_true_eq.mp ((hm1_bit m).symm.trans hm1)) hqm
            · have hq2 : q = ({x, ws 2}, is 2) := by by_contra hne; exact disjoint_left.mp ((hA.2 q hqA _ hA2 hne).2 hqc) hqm (by simp)
              exact hqx (by rw [hq2]; simp)
            · exact disjoint_left.mp ((hA.1 q hqA).2 B2 (hB2c.trans hqc.symm)) (decide_eq_true_eq.mp ((hm2_bit m).symm.trans hm2)) hqm
            · exact disjoint_left.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) (by rw [hT0]; simp) hqm
            · exact disjoint_left.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) (by rw [hT0]; simp) hqm
          have hnbu_k : bit (buW m1 m2 k.1) j.1 = false := by
            have h1 := hbj.1; dsimp only [fu, newB] at h1
            rw [hdiff_b _ csz2 j, hdiff_b u bu j, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
            exact h1.1.2
          have hmatch : ∀ t : Fin 5, (match t.1 with | 0 => buW m1 m2 0 | 1 => buW m1 m2 1 | 2 => buW m1 m2 2 | 3 => buW m1 m2 3 | _ => buW m1 m2 4) = buW m1 m2 t.1 := fun t => by
            rcases t with ⟨tv, htv⟩; interval_cases tv <;> rfl
          have hsf := bit_soloColMaskV_false badE (buW m1 m2 0) (buW m1 m2 1) (buW m1 m2 2) (buW m1 m2 3) (buW m1 m2 4)
            k m j hmk hbe (by rw [hmatch k]; exact hnbu_k) (by rw [hmatch m]; exact hnbu_m)
          exact Bool.false_ne_true (hsf.symm.trans hbj.2)
      exact ⟨z, hzY, q, hqA, hqc, hqeq⟩
    choose yf hyf_Y qf hqf_A hqf_c hqf_eq using hY_ex
    let S_solo := Js.attach.image fun j => yf j.1 j.2
    let Y_nb := nb (remaining M A) (ws k) ∩ Y
    let Y_pz := Y.filter fun y => ∃ q ∈ pzS, y ∈ q.1
    let Y_b1 := if ws k ∈ B1.1 then B1.1 ∩ Y else ∅
    let Y_b2 := if ws k ∈ B2.1 then B2.1 ∩ Y else ∅
    have hY_nb_c : (EOpt.nw o) ≤ Y_nb.card := hnw_le
    have hY_pz_c : (EOpt.p o) ≤ Y_pz.card := by
      rw [hp_eq]
      have hex : ∀ q ∈ pzS, ∃ y ∈ Y_pz, q.1 = {ws k, y} := fun q hq => by
        obtain ⟨hqA, _, hqk, ⟨y, hy⟩⟩ := mem_filter.mp hq
        have hyk : y ≠ ws k := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h ▸ hwkW)
        obtain ⟨z, _, hqeq⟩ := ends (pair2 (hA.1 q hqA).1) hqk
        have hyz : y = z := (show y = ws k ∨ y = z by simpa [hqeq] using (mem_inter.mp hy).1).resolve_left hyk
        exact ⟨y, mem_filter.mpr ⟨(mem_inter.mp hy).2, q, hq, (mem_inter.mp hy).1⟩, hyz ▸ hqeq⟩
      choose g hg_mem hg_eq using hex
      exact card_le_card_of_injOn (fun q => if h : q ∈ pzS then g q h else x)
        (fun q hq => by have hq' := Finset.mem_coe.mp hq; exact Finset.mem_coe.mpr (by dsimp only; rw [dif_pos hq']; exact hg_mem q hq'))
        (fun q1 h1 q2 h2 heq => by
          have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
          dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
          by_contra hne
          exact (hA.2 q1 (mem_filter.mp h1').1 q2 (mem_filter.mp h2').1 hne).1 ((hg_eq q1 h1').trans ((congrArg (fun y => ({ws k, y} : B)) heq).trans (hg_eq q2 h2').symm)))
    have hY_b1_c : (if bit m1 k.1 then 3 - pop5 m1 else 0) ≤ Y_b1.card := by
      dsimp only [Y_b1]; rw [hm1_bit k]; by_cases h : ws k ∈ B1.1
      · simp only [h, decide_true, ↓reduceIte]
        have hd : Disjoint (B1.1 ∩ W) (B1.1 ∩ Y) := Disjoint.mono inter_subset_right inter_subset_right hdisj_YW.symm
        have hu : B1.1 ∩ W ∪ B1.1 ∩ Y = B1.1 := by
          ext v; simp only [mem_union, mem_inter]; constructor; · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
          · intro hv; have hvx : v ≠ x := fun hx => disjoint_left.mp ((hA.1 _ hA1).2 B1 hB1c) (hx ▸ hv) (by simp)
            have := hun_V ▸ mem_univ v; simp only [mem_union, mem_insert, hvx, false_or] at this
            rcases this with hY | hW; exact Or.inr ⟨hv, hY⟩; exact Or.inl ⟨hv, hW⟩
        have hc' := card_union_of_disjoint hd; rw [hu, ← hm1_pop] at hc'
        have h3 := (mem_filter.mp B1.2).2; omega
      · simp [h]
    have hY_b2_c : (if bit m2 k.1 then 3 - pop5 m2 else 0) ≤ Y_b2.card := by
      dsimp only [Y_b2]; rw [hm2_bit k]; by_cases h : ws k ∈ B2.1
      · simp only [h, decide_true, ↓reduceIte]
        have hd : Disjoint (B2.1 ∩ W) (B2.1 ∩ Y) := Disjoint.mono inter_subset_right inter_subset_right hdisj_YW.symm
        have hu : B2.1 ∩ W ∪ B2.1 ∩ Y = B2.1 := by
          ext v; simp only [mem_union, mem_inter]; constructor; · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
          · intro hv; have hvx : v ≠ x := fun hx => disjoint_left.mp ((hA.1 _ hA2).2 B2 hB2c) (hx ▸ hv) (by simp)
            have := hun_V ▸ mem_univ v; simp only [mem_union, mem_insert, hvx, false_or] at this
            rcases this with hY | hW; exact Or.inr ⟨hv, hY⟩; exact Or.inl ⟨hv, hW⟩
        have hc' := card_union_of_disjoint hd; rw [hu, ← hm2_pop] at hc'
        have h3 := (mem_filter.mp B2.2).2; omega
      · simp [h]
    have hS_solo_c : Js.card = S_solo.card := by
      have hinj : Set.InjOn (fun j : ↑Js => yf j.1 j.2) (Js.attach : Set ↑Js) := fun j1 _ j2 _ heq => by
        by_contra hne
        have hqne : qf j1.1 j1.2 ≠ qf j2.1 j2.2 := fun hq => by
          have hc' := (hqf_c j1.1 j1.2).symm.trans ((congrArg Prod.snd hq).trans (hqf_c j2.1 j2.2))
          have := congrArg Fin.val (his_inj hc'); simp at this; exact hne (Subtype.ext (Fin.ext (by omega)))
        exact (hA.2 _ (hqf_A j1.1 j1.2) _ (hqf_A j2.1 j2.2) hqne).1
          ((hqf_eq j1.1 j1.2).trans ((congrArg (fun y => ({ws k, y} : B)) heq).trans (hqf_eq j2.1 j2.2).symm))
      rw [← card_attach, ← card_image_of_injOn hinj]
    have hdisj_5 : Disjoint Y_nb Y_pz ∧ Disjoint (Y_nb ∪ Y_pz) Y_b1 ∧
        Disjoint (Y_nb ∪ Y_pz ∪ Y_b1) Y_b2 ∧ Disjoint (Y_nb ∪ Y_pz ∪ Y_b1 ∪ Y_b2) S_solo := by
      have hne_pair_B : ∀ (e : B) (T : ↑(Triples M)) (y : V), y ∈ Y → e = {ws k, y} → e ∈ Pairs M → ws k ∈ T.1 → y ∈ T.1 → False :=
        fun e T y hy he hP hkT hyT => by
          have hne : e ≠ T.1 := fun h => by have h2 := pair2 hP; have h3 := (mem_filter.mp T.2).2; rw [h] at h2; omega
          have hlin := QuadFrame.linear hL e (QuadCore.subset hM (mem_filter.mp hP).1) T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) hne
          have hsub : ({ws k, y} : B) ⊆ e ∩ T.1 := insert_subset (mem_inter.mpr ⟨by rw [he]; simp, hkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [he]; simp, hyT⟩))
          have hky : ws k ≠ y := fun h => disjoint_left.mp hdisj_YW hy (h ▸ hwkW)
          have := (card_le_card hsub).trans hlin; rw [card_pair hky] at this; omega
      have hnb_pz : Disjoint Y_nb Y_pz := disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨q, hq, hyq⟩ := (mem_filter.mp h2).2
        have hqeq : q.1 = {ws k, y} := by
          obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q (mem_filter.mp hq).1).1) (mem_filter.mp hq).2.2.1
          have hyk : y ≠ ws k := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp h1).2 (h ▸ hwkW)
          have hyz : y = z := (show y = ws k ∨ y = z by simpa [hqe] using hyq).resolve_left hyk
          exact hyz ▸ hqe
        exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨q, (mem_filter.mp hq).1, hqeq⟩)
      have hnb_b1 : Disjoint Y_nb Y_b1 := disjoint_left.mpr fun y h1 h2 => by
        dsimp only [Y_b1] at h2; split_ifs at h2 with hk1
        · exact hne_pair_B {ws k, y} B1 y (mem_inter.mp h1).2 rfl (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1 hk1 (mem_inter.mp h2).1
        · simp at h2
      have hpz_b1 : Disjoint Y_pz Y_b1 := disjoint_left.mpr fun y h1 h2 => by
        dsimp only [Y_b1] at h2; split_ifs at h2 with hk1
        · obtain ⟨q, hq, hyq⟩ := (mem_filter.mp h1).2
          obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q (mem_filter.mp hq).1).1) (mem_filter.mp hq).2.2.1
          have hyk : y ≠ ws k := fun h => disjoint_left.mp hdisj_YW (mem_filter.mp h1).1 (h ▸ hwkW)
          have hyz : y = z := (show y = ws k ∨ y = z by simpa [hqe] using hyq).resolve_left hyk
          exact hne_pair_B q.1 B1 y (mem_filter.mp h1).1 (hyz ▸ hqe) (hA.1 q (mem_filter.mp hq).1).1 hk1 (mem_inter.mp h2).1
        · simp at h2
      have hnb_b2 : Disjoint Y_nb Y_b2 := disjoint_left.mpr fun y h1 h2 => by
        dsimp only [Y_b2] at h2; split_ifs at h2 with hk2
        · exact hne_pair_B {ws k, y} B2 y (mem_inter.mp h1).2 rfl (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1 hk2 (mem_inter.mp h2).1
        · simp at h2
      have hpz_b2 : Disjoint Y_pz Y_b2 := disjoint_left.mpr fun y h1 h2 => by
        dsimp only [Y_b2] at h2; split_ifs at h2 with hk2
        · obtain ⟨q, hq, hyq⟩ := (mem_filter.mp h1).2
          obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q (mem_filter.mp hq).1).1) (mem_filter.mp hq).2.2.1
          have hyk : y ≠ ws k := fun h => disjoint_left.mp hdisj_YW (mem_filter.mp h1).1 (h ▸ hwkW)
          have hyz : y = z := (show y = ws k ∨ y = z by simpa [hqe] using hyq).resolve_left hyk
          exact hne_pair_B q.1 B2 y (mem_filter.mp h1).1 (hyz ▸ hqe) (hA.1 q (mem_filter.mp hq).1).1 hk2 (mem_inter.mp h2).1
        · simp at h2
      have hb1_b2 : Disjoint Y_b1 Y_b2 := disjoint_left.mpr fun y h1 h2 => by
        dsimp only [Y_b1, Y_b2] at h1 h2; split_ifs at h1 with hk1; swap; simp at h1
        split_ifs at h2 with hk2; swap; simp at h2
        have hne : B1.1 ≠ B2.1 := fun h => his_inj.ne (by decide) (hB1c.symm.trans ((congrArg c (Subtype.ext h)).trans hB2c))
        have hlin := QuadFrame.linear hL B1.1 (QuadCore.subset hM (mem_filter.mp B1.2).1) B2.1 (QuadCore.subset hM (mem_filter.mp B2.2).1) hne
        have hsub : ({ws k, y} : B) ⊆ B1.1 ∩ B2.1 := insert_subset (mem_inter.mpr ⟨hk1, hk2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩))
        have hky : ws k ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp h1).2 (h ▸ hwkW)
        have := (card_le_card hsub).trans hlin; rw [card_pair hky] at this; omega
      have hsolo_disj : Disjoint (Y_nb ∪ Y_pz ∪ Y_b1 ∪ Y_b2) S_solo := disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨j, _, rfl⟩ := mem_image.mp h2
        rcases mem_union.mp h1 with h123 | hb2
        · rcases mem_union.mp h123 with h12 | hb1
          · rcases mem_union.mp h12 with hnb | hpz
            · exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp hnb).1)).2 (mem_image.mpr ⟨qf j.1 j.2, hqf_A j.1 j.2, hqf_eq j.1 j.2⟩)
            · obtain ⟨q, hq, hyq⟩ := (mem_filter.mp hpz).2
              have hqne : q ≠ qf j.1 j.2 := fun h => by
                have hF := (mem_filter.mp hq).2.1; rw [h, hqf_c j.1 j.2] at hF
                exact disjoint_left.mp hdisj_FU hF (by rcases j with ⟨j, _⟩; fin_cases j <;> simp [U3])
              obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q (mem_filter.mp hq).1).1) (mem_filter.mp hq).2.2.1
              have hyk : yf j.1 j.2 ≠ ws k := fun h => disjoint_left.mp hdisj_YW (hyf_Y j.1 j.2) (h ▸ hwkW)
              have hyz : yf j.1 j.2 = z := (show yf j.1 j.2 = ws k ∨ yf j.1 j.2 = z by simpa [hqe] using hyq).resolve_left hyk
              exact (hA.2 q (mem_filter.mp hq).1 _ (hqf_A j.1 j.2) hqne).1 ((hyz ▸ hqe).trans (hqf_eq j.1 j.2).symm)
          · dsimp only [Y_b1] at hb1; split_ifs at hb1 with hk1
            · exact hne_pair_B (qf j.1 j.2).1 B1 (yf j.1 j.2) (hyf_Y j.1 j.2) (hqf_eq j.1 j.2) (hA.1 _ (hqf_A j.1 j.2)).1 hk1 (mem_inter.mp hb1).1
            · simp at hb1
        · dsimp only [Y_b2] at hb2; split_ifs at hb2 with hk2
          · exact hne_pair_B (qf j.1 j.2).1 B2 (yf j.1 j.2) (hyf_Y j.1 j.2) (hqf_eq j.1 j.2) (hA.1 _ (hqf_A j.1 j.2)).1 hk2 (mem_inter.mp hb2).1
          · simp at hb2
      exact ⟨hnb_pz, disjoint_union_left.mpr ⟨hnb_b1, hpz_b1⟩,
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hnb_b2, hpz_b2⟩, hb1_b2⟩, hsolo_disj⟩
    have hsubY : Y_nb ∪ Y_pz ∪ Y_b1 ∪ Y_b2 ∪ S_solo ⊆ Y :=
      union_subset (union_subset (union_subset (union_subset inter_subset_right (filter_subset _ _))
        (by dsimp only [Y_b1]; split_ifs; exact inter_subset_right; exact empty_subset _))
        (by dsimp only [Y_b2]; split_ifs; exact inter_subset_right; exact empty_subset _))
        (fun y hy => by obtain ⟨j, _, rfl⟩ := mem_image.mp hy; exact hyf_Y j.1 j.2)
    have hle := (card_le_card hsubY).trans hYcard.le
    rw [card_union_of_disjoint hdisj_5.2.2.2, card_union_of_disjoint hdisj_5.2.2.1,
        card_union_of_disjoint hdisj_5.2.1, card_union_of_disjoint hdisj_5.1] at hle
    unfold uYW at hfreeY_eq; omega
  have hfIn_extra : ∀ j : Fin 3, bit fIn j.1 = true →
      ∃ T ∈ cblk c (is ⟨j.1 + 1, by omega⟩), T ≠ B1 ∧ T ≠ B2 ∧ T ≠ T0 ∧ ws k ∈ T.1 := fun j hj => by
    dsimp only [fIn] at hj
    by_cases hrem : (remA == 0) = true
    · rw [if_pos hrem] at hj
      rw [hand_b newB csz2 j, Bool.and_eq_true] at hj
      rcases hnewB_cases j hj.1 with hex | ⟨q, hqA, hqc, hqk, hqx⟩
      · exact hex
      · exfalso
        have hq_npz : q ∉ pzS := fun h => disjoint_left.mp hdisj_FU (mem_filter.mp h).2.1 (by rw [hqc]; fin_cases j <;> simp [U3])
        have hq_nfu : q ∉ fuS := fun h => by
          obtain ⟨j', hj'c, hj'b⟩ := (mem_filter.mp h).2.2.2.2
          have hjj' : j = j' := Fin.ext (by have := congrArg Fin.val (his_inj (hqc.symm.trans hj'c)); simp at this; omega)
          subst hjj'; dsimp only [fu] at hj'b; rw [hdiff_b newB csz2 j, Bool.and_eq_true, Bool.not_eq_true'] at hj'b
          rw [hj.2] at hj'b; exact Bool.false_ne_true hj'b.2.symm
        have hrem0 : remA = 0 := beq_iff_eq.mp hrem
        have hma_eq : ba + (EOpt.p o) + forcedA = (EOpt.ma o) := by dsimp only [remA] at hrem0; omega
        by_cases hk3 : k.1 < 3
        · have hba1 : ba = 1 := by dsimp only [ba]; simp [Nat.blt_eq, hk3]
          let qx : Entry := if k = 0 then ({x, ws 0}, is 0) else if k = 1 then ({x, ws 1}, is 1) else ({x, ws 2}, is 2)
          have hqx_ai : qx ∈ ai A (ws k) := by fin_cases k; exact mem_filter.mpr ⟨hA0, by simp [qx]⟩; exact mem_filter.mpr ⟨hA1, by simp [qx]⟩; exact mem_filter.mpr ⟨hA2, by simp [qx]⟩; simp at hk3; simp at hk3
          have hqx_x : x ∈ qx.1 := by fin_cases k <;> simp [qx]
          have hq_nqx : q ≠ qx := fun h => hqx (h ▸ hqx_x)
          have hqx_npz : qx ∉ pzS := fun h => by
            obtain ⟨y, hy⟩ := (mem_filter.mp h).2.2.2
            have hyq := (mem_inter.mp hy).1; have hyY := (mem_inter.mp hy).2
            have h2 : y = x ∨ y = ws k := by
              fin_cases k
              · simp [qx] at hyq; exact hyq
              · simp [qx] at hyq; exact hyq
              · simp [qx] at hyq; exact hyq
              · simp at hk3
              · simp at hk3
            rcases h2 with rfl | rfl; exact hxY hyY; exact disjoint_left.mp hdisj_YW hyY hwkW
          have hqx_nfu : qx ∉ fuS := fun h => (mem_filter.mp h).2.2.2.1 hqx_x
          have hle := card_le_card (insert_subset (mem_filter.mpr ⟨hqA, hqk⟩) (insert_subset hqx_ai (union_subset hpzS_sub hfuS_sub)))
          rw [card_insert_of_notMem (by simp [hq_nqx, hq_npz, hq_nfu]), card_insert_of_notMem (by simp [hqx_npz, hqx_nfu]), card_union_of_disjoint hd_pz_fu] at hle
          have hpc : pzS.card = (EOpt.p o) := hp_eq.symm
          have hle' : pzS.card + fuS.card + 1 + 1 ≤ ac A (ws k) := hle
          omega
        · have hba0 : ba = 0 := by dsimp only [ba]; simp [Nat.blt_eq, hk3]
          have hle := card_le_card (insert_subset (mem_filter.mpr ⟨hqA, hqk⟩) (union_subset hpzS_sub hfuS_sub))
          rw [card_insert_of_notMem (by simp [hq_npz, hq_nfu]), card_union_of_disjoint hd_pz_fu] at hle
          have hpc : pzS.card = (EOpt.p o) := hp_eq.symm
          have hle' : pzS.card + fuS.card + 1 ≤ ac A (ws k) := hle
          omega
    · rw [if_neg hrem] at hj; simp [bit, pow2] at hj
  have hcan : fIn ≠ 0 → canExtraV k.1 (EOpt.r o) na (EOpt.p o) (EOpt.ma o) (td0W m1 m2 k.1) (tdMinW m1 m2 csz3 k.1) (qdW m1 m2 k.1) fd = true := fun hne => by
    have hexj : ∃ j : Fin 3, bit fIn j.1 = true := by
      have hlt8 : fIn < 8 := by
        dsimp only [fIn]; split_ifs
        · exact (sa0_bit_mk3 _ _ _).1
        · decide
      have hne0 : ∀ m < 8, m ≠ 0 → bit m 0 = true ∨ bit m 1 = true ∨ bit m 2 = true := by decide
      rcases hne0 fIn hlt8 hne with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨j, hj⟩ := hexj
    obtain ⟨T, hTm, hne1, hne2, hne0, hTk⟩ := hfIn_extra j hj
    have hTU3 : c T = is 1 ∨ c T = is 2 ∨ c T = is 3 := by
      have hcT := (mem_filter.mp hTm).2; fin_cases j; exact Or.inl hcT; exact Or.inr (Or.inl hcT); exact Or.inr (Or.inr hcT)
    have hp_eq' : (EOpt.p o) = (A.filter fun q => q.2 ∈ a1a0_F4 M c A x ({x, ws 0}, is 0) ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card := by
      rw [← hp0_eq]; exact hp_eq
    dsimp only [fd]
    exact subA0_canExtraV_of_extra (csz3 := csz3) hM hc hA hws_inj hWeq hdisj_YW hxW hun_V his_inj hux hF0_12 hA0 hA1 hA2
      hT0 hT0c hB1c hB2c hm1_bit hm2_bit hbadE_free hr_le hna_le hma_ge hp_eq' htdM_le hqd_le hTk hTU3 ⟨hne1, hne2, hne0⟩
  exact ⟨hu_lt, hsub, hsolo_le, hna_le, hused_le_uh, hused_ge, hcan, hfIn_extra, hfu_pair⟩
lemma sa0_F4_eq_insert {M : S} {c : Paint M 7} {A : Assign} {x : V} {ws : Fin 5 → V}
    {is : Fin 4 → I} (his_inj : Function.Injective is) {p0 : Entry}
    (hp0_eq : p0 = ({x, ws 0}, is 0)) (hux : used c A x = {is 0, is 1, is 2, is 3}) :
    let F4 := a1a0_F4 M c A x p0
    let U3 : Finset I := {is 1, is 2, is 3}
    Disjoint F4 U3 ∧ F4 ∪ U3 = univ ∧
    ∀ f : I, f ∈ F4 ↔ f ≠ is 1 ∧ f ≠ is 2 ∧ f ≠ is 3 := by
  intro F4 U3
  have hmem : ∀ f : I, f ∈ F4 ↔ f ≠ is 1 ∧ f ≠ is 2 ∧ f ≠ is 3 := fun f => by
    simp only [F4, a1a0_F4, hp0_eq, mem_insert, mem_sdiff, mem_univ, true_and, hux, mem_singleton]
    constructor
    · rintro (rfl | h)
      · exact ⟨his_inj.ne (by decide), his_inj.ne (by decide), his_inj.ne (by decide)⟩
      · exact ⟨fun he => h (Or.inr (Or.inl he)), fun he => h (Or.inr (Or.inr (Or.inl he))), fun he => h (Or.inr (Or.inr (Or.inr he)))⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases h0 : f = is 0
      · exact Or.inl h0
      · exact Or.inr (by rintro (rfl | rfl | rfl | rfl) <;> contradiction)
  refine ⟨disjoint_left.mpr fun f hf hu => ?_, ?_, hmem⟩
  · have := (hmem f).mp hf
    simp only [U3, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> [exact this.1 rfl; exact this.2.1 rfl; exact this.2.2 rfl]
  · ext f; simp only [mem_union, mem_univ, iff_true, hmem, U3, mem_insert, mem_singleton]
    by_cases h1 : f = is 1; exact Or.inr (Or.inl h1)
    by_cases h2 : f = is 2; exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : f = is 3; exact Or.inr (Or.inr (Or.inr h3))
    exact Or.inl ⟨h1, h2, h3⟩
lemma sa0_F0_card3 {M : S} {c : Paint M 7} {A : Assign} {x : V} {is : Fin 4 → I}
    (his_inj : Function.Injective is) (hux : used c A x = {is 0, is 1, is 2, is 3}) :
    ∃ f1 f2 f3 : I, f1 ≠ f2 ∧ f1 ≠ f3 ∧ f2 ≠ f3 ∧
      ((univ : Finset I) \ used c A x) = {f1, f2, f3} := by
  have hux4 : (used c A x).card = 4 := by
    rw [hux, card_insert_of_notMem (by simp [his_inj.ne (by decide : (0 : Fin 4) ≠ 1), his_inj.ne (by decide : (0 : Fin 4) ≠ 2), his_inj.ne (by decide : (0 : Fin 4) ≠ 3)]),
        card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
        card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
  have hc3 : ((univ : Finset I) \ used c A x).card = 3 := by
    have := card_sdiff_add_card_eq_card (subset_univ (used c A x))
    rw [card_univ, Fintype.card_fin, hux4] at this; omega
  exact card_eq_three.mp hc3
lemma sa0_c2_linear_ineq (a : Nat) :
    a ≤ a.choose 2 + 1 ∧ 2 * a ≤ a.choose 2 + 3 ∧ 3 * a ≤ a.choose 2 + 6 := by
  rw [Nat.choose_two_right]
  have h0 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a ≥ 4 := by omega
  rcases h0 with rfl | rfl | rfl | rfl | h4
  · decide
  · decide
  · decide
  · decide
  · have hmul : 3 * (a - 1) ≤ a * (a - 1) := Nat.mul_le_mul_right (a - 1) (by omega)
    have hmul2 : 2 * (3 * a - 6) ≤ a * (a - 1) := by
      have h1 : 2 * (3 * a - 6) = 6 * (a - 2) := by omega
      rw [h1]
      have h2 : 4 ≤ a := h4
      have h3 : 6 * (a - 2) ≤ a * (a - 1) := by
        rcases (show a = 4 ∨ a = 5 ∨ a ≥ 6 by omega) with rfl | rfl | h6
        · decide
        · decide
        · exact (Nat.mul_le_mul_left 6 (by omega : a - 2 ≤ a - 1)).trans (Nat.mul_le_mul_right (a - 1) h6)
      exact h3
    omega
set_option maxHeartbeats 800000 in
lemma subA0_Y_and_S8_pairs {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hYeq : Y = nb (remaining M A) x) (hYcard : Y.card = 6)
    (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    (hF4_sub_Y : ∀ y ∈ Y, a1a0_F4 M c A x p0 ⊆ used c A y)
    (hnoAY : ∀ q ∈ A, q.2 ∈ a1a0_F4 M c A x p0 → ¬ q.1 ⊆ Y)
    (hno_xY : ∀ y ∈ Y, ∀ q ∈ A, ¬ (x ∈ q.1 ∧ y ∈ q.1)) :
    let F4 := a1a0_F4 M c A x p0
    let F0 := (univ : Finset I) \ used c A x
    let U3 : Finset I := {is 1, is 2, is 3}
    let S8 : B := Y ∪ {ws 1, ws 2}
    let RF4 := (Triples M).attach.filter fun T => c T ∈ F4
    let RU3 := (Triples M).attach.filter fun T => c T ∈ U3
    let AYU := A.filter fun q => q.2 ∈ U3 ∧ q.1 ⊆ Y
    let P := ∑ k : Fin 5, (A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card
    let eRYW := ∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y).card
    let covSum := (Y.filter fun y => is 1 ∈ used c A y).card +
                  (Y.filter fun y => is 2 ∈ used c A y).card +
                  (Y.filter fun y => is 3 ∈ used c A y).card
    let tY_U3 := (∑ T ∈ cblk c (is 1), (T.1 ∩ Y).card) +
                 (∑ T ∈ cblk c (is 2), (T.1 ∩ Y).card) +
                 (∑ T ∈ cblk c (is 3), (T.1 ∩ Y).card)
    let pz1 := (A.filter fun q => q.2 ∈ F4 ∧ ws 1 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card
    let pz2 := (A.filter fun q => q.2 ∈ F4 ∧ ws 2 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card
    (∑ T ∈ RU3, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ RF4, (T.1 ∩ Y).card.choose 2) + AYU.card ≤ 15 ∧
    (∑ T ∈ RU3, (T.1 ∩ S8).card.choose 2) + (∑ T ∈ RF4, (T.1 ∩ S8).card.choose 2) +
      (A.filter fun q => q.2 ∈ F0 ∧ q.1 = {ws 1, ws 2}).card +
      (if ({ws 1, ws 2} : B) ∈ remaining M A then 1 else 0) +
      (nb (remaining M A) (ws 1) ∩ Y).card + (nb (remaining M A) (ws 2) ∩ Y).card + pz1 + pz2 ≤ 28 ∧
    ∑ T ∈ RF4, (T.1 ∩ Y).card = 24 - P ∧
    tY_U3 + covSum ≤ 12 + P - eRYW ∧
    24 + covSum ≤ ∑ y ∈ Y, (used c A y).card ∧
    6 + eRYW ≤ ∑ y ∈ Y, rdeg M A y ∧
    P ≤ ∑ y ∈ Y, ac A y ∧
    2 * (24 + covSum) + 2 * (6 + eRYW) ≤ 66 + ∑ y ∈ Y, pd M y := by
  intro F4 F0 U3 S8 RF4 RU3 AYU P eRYW covSum tY_U3 pz1 pz2
  have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
  have hlinM : Linear M := fun a ha b hb hab =>
    QuadFrame.linear hL a (QuadCore.subset hM ha) b (QuadCore.subset hM hb) hab
  have hM_triples : Triples M ⊆ M := filter_subset _ _
  have hTriples_split : ∀ g : B → Nat,
      ∑ T ∈ Triples M, g T = (∑ T ∈ RU3, g T.1) + (∑ T ∈ RF4, g T.1) := fun g => by
    have h1 : ∑ T ∈ Triples M, g T = ∑ T ∈ (Triples M).attach, g T.1 := (sum_attach (Triples M) g).symm
    rw [h1]
    have hd : Disjoint RU3 RF4 := disjoint_left.mpr fun T h1 h2 =>
      disjoint_left.mp hFU.1 (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hu : RU3 ∪ RF4 = (Triples M).attach := by
      ext T; simp only [RU3, RF4, mem_union, mem_filter, mem_attach, true_and]
      have := hFU.2.1; exact ⟨fun _ => trivial, fun _ => by
        have hm : c T ∈ F4 ∪ U3 := by rw [this]; exact mem_univ _
        exact (mem_union.mp hm).symm⟩
    rw [← hu, sum_union hd]
  have hY15 : (∑ T ∈ RU3, (T.1 ∩ Y).card.choose 2) + (∑ T ∈ RF4, (T.1 ∩ Y).card.choose 2) + AYU.card ≤ 15 := by
    have hsub : Triples M ∪ AYU.image Prod.fst ⊆ M :=
      union_subset hM_triples (fun e he => by
        obtain ⟨q, hq, rfl⟩ := mem_image.mp he
        exact (mem_filter.mp (hA.1 q (mem_filter.mp hq).1).1).1)
    have hlin : Linear (Triples M ∪ AYU.image Prod.fst) :=
      fun a ha b hb hab => hlinM a (hsub ha) b (hsub hb) hab
    have hdisj : Disjoint (Triples M) (AYU.image Prod.fst) := disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp h2
      have h3 : 3 ≤ q.1.card := (mem_filter.mp h1).2
      have h2' : q.1.card = 2 := pair2 (hA.1 q (mem_filter.mp hq).1).1
      omega
    have hle := sum_choose_two_inter_le hlin Y
    rw [sum_union hdisj, hTriples_split (fun T => (T ∩ Y).card.choose 2), hYcard] at hle
    have hAYU_sum : ∑ e ∈ AYU.image Prod.fst, (e ∩ Y).card.choose 2 = AYU.card := by
      have hinj : Set.InjOn Prod.fst (AYU : Set Entry) := fun a ha b hb he => by
        by_contra hne
        exact (hA.2 a (mem_filter.mp (mem_coe.mp ha)).1 b (mem_filter.mp (mem_coe.mp hb)).1 hne).1 he
      rw [sum_image hinj]
      calc ∑ q ∈ AYU, (q.1 ∩ Y).card.choose 2
          = ∑ _q ∈ AYU, 1 := sum_congr rfl fun q hq => by
            rw [inter_eq_left.mpr (mem_filter.mp hq).2.2, pair2 (hA.1 q (mem_filter.mp hq).1).1]; rfl
        _ = AYU.card := by rw [sum_const, smul_eq_mul, mul_one]
    rw [hAYU_sum] at hle; exact hle
  have hS8_28 :
      (∑ T ∈ RU3, (T.1 ∩ S8).card.choose 2) + (∑ T ∈ RF4, (T.1 ∩ S8).card.choose 2) +
        (A.filter fun q => q.2 ∈ F0 ∧ q.1 = {ws 1, ws 2}).card +
        (if ({ws 1, ws 2} : B) ∈ remaining M A then 1 else 0) +
        (nb (remaining M A) (ws 1) ∩ Y).card + (nb (remaining M A) (ws 2) ∩ Y).card + pz1 + pz2 ≤ 28 := by
    have hw1W : ws 1 ∈ W := by rw [hWeq]; simp
    have hw2W : ws 2 ∈ W := by rw [hWeq]; simp
    have hw1Y : ws 1 ∉ Y := fun h => disjoint_left.mp hdisj_YW h hw1W
    have hw2Y : ws 2 ∉ Y := fun h => disjoint_left.mp hdisj_YW h hw2W
    have hw12 : ws 1 ≠ ws 2 := hws_inj.ne (by decide)
    have hS8card : S8.card = 8 := by
      have hd : Disjoint Y ({ws 1, ws 2} : B) := disjoint_left.mpr fun v hv h12 => by
        rcases (show v = ws 1 ∨ v = ws 2 by simpa using h12) with rfl | rfl; exact hw1Y hv; exact hw2Y hv
      rw [card_union_of_disjoint hd, hYcard, card_pair hw12]
    let E1 := (A.filter fun q => q.2 ∈ F0 ∧ q.1 = {ws 1, ws 2}).image Prod.fst
    let E2 : Finset B := if ({ws 1, ws 2} : B) ∈ remaining M A then {{ws 1, ws 2}} else ∅
    let E3 := (nb (remaining M A) (ws 1) ∩ Y).image fun y => ({ws 1, y} : B)
    let E4 := (nb (remaining M A) (ws 2) ∩ Y).image fun y => ({ws 2, y} : B)
    let P1 := A.filter fun q => q.2 ∈ F4 ∧ ws 1 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
    let P2 := A.filter fun q => q.2 ∈ F4 ∧ ws 2 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
    let E5 := P1.image Prod.fst
    let E6 := P2.image Prod.fst
    have hE1_card : E1.card = (A.filter fun q => q.2 ∈ F0 ∧ q.1 = {ws 1, ws 2}).card :=
      card_image_of_injOn fun a ha b hb he => by
        by_contra hne; exact (hA.2 a (mem_filter.mp (mem_coe.mp ha)).1 b (mem_filter.mp (mem_coe.mp hb)).1 hne).1 he
    have hE2_card : E2.card = if ({ws 1, ws 2} : B) ∈ remaining M A then 1 else 0 := by
      dsimp only [E2]; split_ifs <;> simp
    have hE3_card : E3.card = (nb (remaining M A) (ws 1) ∩ Y).card :=
      card_image_of_injOn fun y1 hy1 y2 hy2 he => by
        have h1 : y1 ∈ ({ws 1, y2} : B) := he ▸ (by simp)
        rcases (show y1 = ws 1 ∨ y1 = y2 by simpa using h1) with rfl | h
        · exact (hw1Y (mem_inter.mp (mem_coe.mp hy1)).2).elim
        · exact h
    have hE4_card : E4.card = (nb (remaining M A) (ws 2) ∩ Y).card :=
      card_image_of_injOn fun y1 hy1 y2 hy2 he => by
        have h1 : y1 ∈ ({ws 2, y2} : B) := he ▸ (by simp)
        rcases (show y1 = ws 2 ∨ y1 = y2 by simpa using h1) with rfl | h
        · exact (hw2Y (mem_inter.mp (mem_coe.mp hy1)).2).elim
        · exact h
    have hE5_card : E5.card = pz1 :=
      card_image_of_injOn fun a ha b hb he => by
        by_contra hne; exact (hA.2 a (mem_filter.mp (mem_coe.mp ha)).1 b (mem_filter.mp (mem_coe.mp hb)).1 hne).1 he
    have hE6_card : E6.card = pz2 :=
      card_image_of_injOn fun a ha b hb he => by
        by_contra hne; exact (hA.2 a (mem_filter.mp (mem_coe.mp ha)).1 b (mem_filter.mp (mem_coe.mp hb)).1 hne).1 he
    have hE1_p : ∀ e ∈ E1, e ∈ A.image Prod.fst ∧ e = {ws 1, ws 2} := fun e he => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp he
      exact ⟨mem_image.mpr ⟨q, (mem_filter.mp hq).1, rfl⟩, (mem_filter.mp hq).2.2⟩
    have hE2_p : ∀ e ∈ E2, e ∈ remaining M A ∧ e = {ws 1, ws 2} := fun e he => by
      dsimp only [E2] at he; split_ifs at he with h
      · rw [mem_singleton] at he; exact ⟨he ▸ h, he⟩
      · simp at he
    have hE3_p : ∀ e ∈ E3, e ∈ remaining M A ∧ ∃ y ∈ Y, e = {ws 1, y} := fun e he => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp he
      exact ⟨mem_nb.mp (mem_inter.mp hy).1, y, (mem_inter.mp hy).2, rfl⟩
    have hE4_p : ∀ e ∈ E4, e ∈ remaining M A ∧ ∃ y ∈ Y, e = {ws 2, y} := fun e he => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp he
      exact ⟨mem_nb.mp (mem_inter.mp hy).1, y, (mem_inter.mp hy).2, rfl⟩
    have hE5_p : ∀ e ∈ E5, e ∈ A.image Prod.fst ∧ ∃ y ∈ Y, e = {ws 1, y} := fun e he => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp he
      obtain ⟨y, hy⟩ := (mem_filter.mp hq).2.2.2
      obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q (mem_filter.mp hq).1).1) (mem_filter.mp hq).2.2.1
      have hyw : y ≠ ws 1 := fun h => hw1Y (h ▸ (mem_inter.mp hy).2)
      have hyz : y = z := (show y = ws 1 ∨ y = z by simpa [hqe] using (mem_inter.mp hy).1).resolve_left hyw
      exact ⟨mem_image.mpr ⟨q, (mem_filter.mp hq).1, rfl⟩, y, (mem_inter.mp hy).2, hyz ▸ hqe⟩
    have hE6_p : ∀ e ∈ E6, e ∈ A.image Prod.fst ∧ ∃ y ∈ Y, e = {ws 2, y} := fun e he => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp he
      obtain ⟨y, hy⟩ := (mem_filter.mp hq).2.2.2
      obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q (mem_filter.mp hq).1).1) (mem_filter.mp hq).2.2.1
      have hyw : y ≠ ws 2 := fun h => hw2Y (h ▸ (mem_inter.mp hy).2)
      have hyz : y = z := (show y = ws 2 ∨ y = z by simpa [hqe] using (mem_inter.mp hy).1).resolve_left hyw
      exact ⟨mem_image.mpr ⟨q, (mem_filter.mp hq).1, rfl⟩, y, (mem_inter.mp hy).2, hyz ▸ hqe⟩
    have hpair_ne1 : ∀ y ∈ Y, ({ws 1, y} : B) ≠ {ws 1, ws 2} := fun y hy he => by
      have h : y ∈ ({ws 1, ws 2} : B) := he ▸ (by simp)
      rcases (show y = ws 1 ∨ y = ws 2 by simpa using h) with rfl | rfl; exact hw1Y hy; exact hw2Y hy
    have hpair_ne2 : ∀ y ∈ Y, ({ws 2, y} : B) ≠ {ws 1, ws 2} := fun y hy he => by
      have h : y ∈ ({ws 1, ws 2} : B) := he ▸ (by simp)
      rcases (show y = ws 1 ∨ y = ws 2 by simpa using h) with rfl | rfl; exact hw1Y hy; exact hw2Y hy
    have hpair_ne12 : ∀ y1 ∈ Y, ∀ y2 ∈ Y, ({ws 1, y1} : B) ≠ {ws 2, y2} := fun y1 _ y2 hy2 he => by
      have h : ws 1 ∈ ({ws 2, y2} : B) := he ▸ (by simp)
      rcases (show ws 1 = ws 2 ∨ ws 1 = y2 by simpa using h) with h | h; exact hw12 h; exact hw1Y (h ▸ hy2)
    let P_S8 := E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6
    have hdisj_rem_A : ∀ e, e ∈ remaining M A → e ∈ A.image Prod.fst → False := fun e h1 h2 =>
      (mem_sdiff.mp h1).2 h2
    have hP_card : P_S8.card = E1.card + E2.card + E3.card + E4.card + E5.card + E6.card := by
      have d12 : Disjoint E1 E2 := disjoint_left.mpr fun e h1 h2 => hdisj_rem_A e (hE2_p e h2).1 (hE1_p e h1).1
      have d13 : Disjoint E1 E3 := disjoint_left.mpr fun e h1 h2 => hdisj_rem_A e (hE3_p e h2).1 (hE1_p e h1).1
      have d23 : Disjoint E2 E3 := disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨y, hy, he⟩ := (hE3_p e h2).2; exact hpair_ne1 y hy (he.symm.trans (hE2_p e h1).2)
      have d14 : Disjoint E1 E4 := disjoint_left.mpr fun e h1 h2 => hdisj_rem_A e (hE4_p e h2).1 (hE1_p e h1).1
      have d24 : Disjoint E2 E4 := disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨y, hy, he⟩ := (hE4_p e h2).2; exact hpair_ne2 y hy (he.symm.trans (hE2_p e h1).2)
      have d34 : Disjoint E3 E4 := disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨y1, hy1, he1⟩ := (hE3_p e h1).2; obtain ⟨y2, hy2, he2⟩ := (hE4_p e h2).2
        exact hpair_ne12 y1 hy1 y2 hy2 (he1.symm.trans he2)
      have d15 : Disjoint E1 E5 := disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨y, hy, he⟩ := (hE5_p e h2).2; exact hpair_ne1 y hy (he.symm.trans (hE1_p e h1).2)
      have d25 : Disjoint E2 E5 := disjoint_left.mpr fun e h1 h2 => hdisj_rem_A e (hE2_p e h1).1 (hE5_p e h2).1
      have d35 : Disjoint E3 E5 := disjoint_left.mpr fun e h1 h2 => hdisj_rem_A e (hE3_p e h1).1 (hE5_p e h2).1
      have d45 : Disjoint E4 E5 := disjoint_left.mpr fun e h1 h2 => hdisj_rem_A e (hE4_p e h1).1 (hE5_p e h2).1
      have d16 : Disjoint E1 E6 := disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨y, hy, he⟩ := (hE6_p e h2).2; exact hpair_ne2 y hy (he.symm.trans (hE1_p e h1).2)
      have d26 : Disjoint E2 E6 := disjoint_left.mpr fun e h1 h2 => hdisj_rem_A e (hE2_p e h1).1 (hE6_p e h2).1
      have d36 : Disjoint E3 E6 := disjoint_left.mpr fun e h1 h2 => hdisj_rem_A e (hE3_p e h1).1 (hE6_p e h2).1
      have d46 : Disjoint E4 E6 := disjoint_left.mpr fun e h1 h2 => hdisj_rem_A e (hE4_p e h1).1 (hE6_p e h2).1
      have d56 : Disjoint E5 E6 := disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨y1, hy1, he1⟩ := (hE5_p e h1).2; obtain ⟨y2, hy2, he2⟩ := (hE6_p e h2).2
        exact hpair_ne12 y1 hy1 y2 hy2 (he1.symm.trans he2)
      have du1 : Disjoint (E1 ∪ E2) E3 := disjoint_union_left.mpr ⟨d13, d23⟩
      have du2 : Disjoint (E1 ∪ E2 ∪ E3) E4 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d14, d24⟩, d34⟩
      have du3 : Disjoint (E1 ∪ E2 ∪ E3 ∪ E4) E5 :=
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d15, d25⟩, d35⟩, d45⟩
      have du4 : Disjoint (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5) E6 :=
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨d16, d26⟩, d36⟩, d46⟩, d56⟩
      dsimp only [P_S8]
      rw [card_union_of_disjoint du4, card_union_of_disjoint du3, card_union_of_disjoint du2,
          card_union_of_disjoint du1, card_union_of_disjoint d12]
    have hP_prop : ∀ e ∈ P_S8, e ∈ Pairs M ∧ e ⊆ S8 := fun e he => by
      have hpair_of_A : e ∈ A.image Prod.fst → e ∈ Pairs M := fun h => by
        obtain ⟨q, hq, rfl⟩ := mem_image.mp h; exact (hA.1 q hq).1
      have hpair_of_rem : e ∈ remaining M A → e ∈ Pairs M := fun h => (mem_sdiff.mp h).1
      have hsub12 : ({ws 1, ws 2} : B) ⊆ S8 := subset_union_right
      have hsub1y : ∀ y ∈ Y, ({ws 1, y} : B) ⊆ S8 := fun y hy v hv => by
        rcases (show v = ws 1 ∨ v = y by simpa using hv) with rfl | rfl
        · exact mem_union_right _ (by simp)
        · exact mem_union_left _ hy
      have hsub2y : ∀ y ∈ Y, ({ws 2, y} : B) ⊆ S8 := fun y hy v hv => by
        rcases (show v = ws 2 ∨ v = y by simpa using hv) with rfl | rfl
        · exact mem_union_right _ (by simp)
        · exact mem_union_left _ hy
      simp only [P_S8, mem_union] at he
      rcases he with (((((h | h) | h) | h) | h) | h)
      · exact ⟨hpair_of_A (hE1_p e h).1, (hE1_p e h).2 ▸ hsub12⟩
      · exact ⟨hpair_of_rem (hE2_p e h).1, (hE2_p e h).2 ▸ hsub12⟩
      · obtain ⟨y, hy, heq⟩ := (hE3_p e h).2; exact ⟨hpair_of_rem (hE3_p e h).1, heq ▸ hsub1y y hy⟩
      · obtain ⟨y, hy, heq⟩ := (hE4_p e h).2; exact ⟨hpair_of_rem (hE4_p e h).1, heq ▸ hsub2y y hy⟩
      · obtain ⟨y, hy, heq⟩ := (hE5_p e h).2; exact ⟨hpair_of_A (hE5_p e h).1, heq ▸ hsub1y y hy⟩
      · obtain ⟨y, hy, heq⟩ := (hE6_p e h).2; exact ⟨hpair_of_A (hE6_p e h).1, heq ▸ hsub2y y hy⟩
    have hsubM : Triples M ∪ P_S8 ⊆ M :=
      union_subset hM_triples (fun e he => (mem_filter.mp (hP_prop e he).1).1)
    have hdisjTP : Disjoint (Triples M) P_S8 := disjoint_left.mpr fun e h1 h2 => by
      have h3 : 3 ≤ e.card := (mem_filter.mp h1).2
      have h2' : e.card = 2 := pair2 (hP_prop e h2).1
      omega
    have hle := sum_choose_two_inter_le (fun a ha b hb hab => hlinM a (hsubM ha) b (hsubM hb) hab) S8
    rw [sum_union hdisjTP, hTriples_split (fun T => (T ∩ S8).card.choose 2), hS8card] at hle
    have hP_sum : ∑ e ∈ P_S8, (e ∩ S8).card.choose 2 = P_S8.card := by
      calc ∑ e ∈ P_S8, (e ∩ S8).card.choose 2
          = ∑ _e ∈ P_S8, 1 := sum_congr rfl fun e he => by
            rw [inter_eq_left.mpr (hP_prop e he).2, pair2 (hP_prop e he).1]; rfl
        _ = P_S8.card := by rw [sum_const, smul_eq_mul, mul_one]
    rw [hP_sum, hP_card, hE1_card, hE2_card, hE3_card, hE4_card, hE5_card, hE6_card] at hle
    have h28 : (8 : Nat).choose 2 = 28 := by decide
    omega
  let AF4Y := A.filter fun q => q.2 ∈ F4 ∧ (q.1 ∩ Y).Nonempty
  have hAF4Y_card1 : ∀ q ∈ AF4Y, (q.1 ∩ Y).card = 1 := fun q hq => by
    obtain ⟨hqA, hqc, ⟨y, hy⟩⟩ := mem_filter.mp hq
    have hge1 : 1 ≤ (q.1 ∩ Y).card := card_pos.mpr ⟨y, hy⟩
    have hle2 : (q.1 ∩ Y).card ≤ 2 := (card_le_card inter_subset_left).trans (pair2 (hA.1 q hqA).1).le
    have hne2 : (q.1 ∩ Y).card ≠ 2 := fun h2 => by
      have hsub : q.1 ⊆ Y := by
        have heq : q.1 ∩ Y = q.1 := eq_of_subset_of_card_le inter_subset_left (by rw [h2, pair2 (hA.1 q hqA).1])
        rw [← heq]; exact inter_subset_right
      exact hnoAY q hqA hqc hsub
    omega
  have hAF4Y_W : ∀ q ∈ AF4Y, (q.1 ∩ W).card = 1 := fun q hq => by
    obtain ⟨hqA, _, ⟨y, hy⟩⟩ := mem_filter.mp hq
    have hc1 := hAF4Y_card1 q hq
    obtain ⟨z, hzy, hqe⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp hy).1
    have hzY : z ∉ Y := fun hzY => by
      have h2 : ({y, z} : B) ⊆ q.1 ∩ Y := insert_subset hy (singleton_subset_iff.mpr (mem_inter.mpr ⟨hqe ▸ by simp, hzY⟩))
      have := card_le_card h2; rw [card_pair hzy.symm, hc1] at this; omega
    have hzx : z ≠ x := fun h => hno_xY y (mem_inter.mp hy).2 q hqA ⟨h ▸ hqe ▸ by simp, (mem_inter.mp hy).1⟩
    have hzW : z ∈ W := by
      have hm : z ∈ insert x Y ∪ W := hun_V ▸ mem_univ z
      rcases mem_union.mp hm with h1 | hW
      · rcases mem_insert.mp h1 with rfl | hY; exact (hzx rfl).elim; exact (hzY hY).elim
      · exact hW
    have heq : q.1 ∩ W = {z} := by
      ext v; simp only [mem_inter, hqe, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hvW⟩
        · exact (disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 hvW).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hzW⟩
    rw [heq, card_singleton]
  have hAF4Y_eq_P : AF4Y.card = P := by
    calc AF4Y.card = ∑ q ∈ AF4Y, (q.1 ∩ W).card := by
            rw [sum_congr rfl hAF4Y_W, sum_const, smul_eq_mul, mul_one]
      _ = ∑ w ∈ W, (AF4Y.filter fun q => w ∈ q.1).card := sum_inter_incidence AF4Y Prod.fst W
      _ = ∑ k : Fin 5, (AF4Y.filter fun q => ws k ∈ q.1).card := by
            rw [sa0_sum_W hws_inj hWeq, sa0_sum_fin5]
      _ = P := sum_congr rfl fun k _ => by
            congr 1; ext q; simp only [AF4Y, mem_filter]; tauto
  have hF4_Y_sum : ∑ T ∈ RF4, (T.1 ∩ Y).card = 24 - P := by
    have hF4c : F4.card = 4 := by
      have hc := a1a0_F4_card hc hA (x := x) (p := p0)
      have hU3c : U3.card = 3 := by
        rw [card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
            card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
      have hun := card_union_of_disjoint hFU.1
      have hI7 : (univ : Finset I).card = 7 := by decide
      rw [hFU.2.1, hI7] at hun; dsimp only [F4, U3] at hU3c hun ⊢; omega
    have hpt : ∀ y ∈ Y, (RF4.filter fun T => y ∈ T.1).card + (AF4Y.filter fun q => y ∈ q.1).card = 4 := fun y hy => by
      have hdisj : Disjoint ((RF4.filter fun T => y ∈ T.1).image c) ((AF4Y.filter fun q => y ∈ q.1).image Prod.snd) := by
        rw [disjoint_left]; intro col h1 h2
        obtain ⟨T, hT, rfl⟩ := mem_image.mp h1
        obtain ⟨q, hq, hqc⟩ := mem_image.mp h2
        exact disjoint_left.mp ((hA.1 q (mem_filter.mp (mem_filter.mp hq).1).1).2 T hqc.symm)
          (mem_filter.mp hT).2 (mem_filter.mp hq).2
      have hTc : ((RF4.filter fun T => y ∈ T.1).image c).card = (RF4.filter fun T => y ∈ T.1).card :=
        card_image_of_injOn fun a ha b hb he => by
          by_contra hne; exact hc a b hne ⟨y, mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp ha)).2, (mem_filter.mp (mem_coe.mp hb)).2⟩⟩ he
      have hAc : ((AF4Y.filter fun q => y ∈ q.1).image Prod.snd).card = (AF4Y.filter fun q => y ∈ q.1).card :=
        card_image_of_injOn fun a ha b hb he => by
          by_contra hne; exact disjoint_left.mp ((hA.2 a (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).1 b (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).1 hne).2 he)
            (mem_filter.mp (mem_coe.mp ha)).2 (mem_filter.mp (mem_coe.mp hb)).2
      have heq : ((RF4.filter fun T => y ∈ T.1).image c) ∪ ((AF4Y.filter fun q => y ∈ q.1).image Prod.snd) = F4 := by
        ext col; simp only [mem_union, mem_image, mem_filter, RF4, AF4Y, mem_attach, true_and]
        constructor
        · rintro (⟨T, ⟨hTF, _⟩, rfl⟩ | ⟨q, ⟨⟨_, hqF, _⟩, _⟩, rfl⟩); exact hTF; exact hqF
        · intro hcol
          rcases mem_union.mp (hF4_sub_Y y hy hcol) with ht | hp
          · obtain ⟨T, hyT, hTc'⟩ := mem_tc.mp ht
            exact Or.inl ⟨T, ⟨hTc' ▸ hcol, hyT⟩, hTc'⟩
          · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hp
            exact Or.inr ⟨q, ⟨⟨hqA, hqc ▸ hcol, ⟨y, mem_inter.mpr ⟨hyq, hy⟩⟩⟩, hyq⟩, hqc⟩
      have hc' := congrArg Finset.card heq
      rw [card_union_of_disjoint hdisj, hTc, hAc, hF4c] at hc'; exact hc'
    have hsum24 : (∑ y ∈ Y, (RF4.filter fun T => y ∈ T.1).card) + (∑ y ∈ Y, (AF4Y.filter fun q => y ∈ q.1).card) = 24 := by
      rw [← sum_add_distrib, sum_congr rfl hpt, sum_const, smul_eq_mul, hYcard]
    have h1 : ∑ y ∈ Y, (RF4.filter fun T => y ∈ T.1).card = ∑ T ∈ RF4, (T.1 ∩ Y).card :=
      (sum_inter_incidence RF4 Subtype.val Y).symm
    have h2 : ∑ y ∈ Y, (AF4Y.filter fun q => y ∈ q.1).card = P := by
      rw [← sum_inter_incidence AF4Y Prod.fst Y, sum_congr rfl hAF4Y_card1, sum_const, smul_eq_mul, mul_one, hAF4Y_eq_P]
    omega
  have hY_used : 24 + covSum ≤ ∑ y ∈ Y, (used c A y).card := by
    have hF4c : F4.card = 4 := by
      have hU3c : U3.card = 3 := by
        rw [card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
            card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
      have hun := card_union_of_disjoint hFU.1
      have hI7 : (univ : Finset I).card = 7 := by decide
      rw [hFU.2.1, hI7] at hun; dsimp only [F4, U3] at hU3c hun ⊢; omega
    have hpt : ∀ y ∈ Y, 4 + (used c A y ∩ U3).card ≤ (used c A y).card := fun y hy => by
      have hd : Disjoint F4 (used c A y ∩ U3) := hFU.1.mono_right inter_subset_right
      have hsub : F4 ∪ (used c A y ∩ U3) ⊆ used c A y := union_subset (hF4_sub_Y y hy) inter_subset_left
      have := card_le_card hsub; rw [card_union_of_disjoint hd, hF4c] at this; exact this
    have hU3_sum : ∑ y ∈ Y, (used c A y ∩ U3).card = covSum := by
      have h1 : ∑ y ∈ Y, (used c A y ∩ U3).card = ∑ j ∈ U3, (Y.filter fun y => j ∈ used c A y).card := by
        calc ∑ y ∈ Y, (used c A y ∩ U3).card
            = ∑ y ∈ Y, ∑ j ∈ U3, if j ∈ used c A y then 1 else 0 := sum_congr rfl fun y _ => by
                rw [← sum_filter, card_eq_sum_ones]; congr 1; ext j; simp [mem_inter, mem_filter, and_comm]
          _ = ∑ j ∈ U3, ∑ y ∈ Y, if j ∈ used c A y then 1 else 0 := sum_comm
          _ = ∑ j ∈ U3, (Y.filter fun y => j ∈ used c A y).card := sum_congr rfl fun j _ => by
                rw [← sum_filter, card_eq_sum_ones]
      rw [h1]
      dsimp only [U3, covSum]
      rw [sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
          sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]; omega
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_const, smul_eq_mul, hYcard, hU3_sum] at hsum; exact hsum
  have hY_rdeg : 6 + eRYW ≤ ∑ y ∈ Y, rdeg M A y := by
    have h1 : ∑ y ∈ Y, rdeg M A y = (∑ y ∈ Y, (rdeg M A y - 1)) + 6 := by
      have hpt : ∀ y ∈ Y, rdeg M A y = (rdeg M A y - 1) + 1 := fun y hy => by
        have h1' : 1 ≤ rdeg M A y := card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨mem_nb.mp (hYeq ▸ hy), by simp⟩⟩
        omega
      rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, hYcard, mul_one]
    have h2 : ∑ y ∈ Y, (nb (remaining M A) y ∩ W).card = eRYW := by
      have hsym : ∀ y ∈ Y, ∀ w ∈ W, w ∈ nb (remaining M A) y ↔ y ∈ nb (remaining M A) w := fun y _ w _ => by
        rw [mem_nb, mem_nb, Finset.pair_comm]
      calc ∑ y ∈ Y, (nb (remaining M A) y ∩ W).card
          = ∑ y ∈ Y, ∑ w ∈ W, if w ∈ nb (remaining M A) y then 1 else 0 := sum_congr rfl fun y _ => by
              rw [← sum_filter, card_eq_sum_ones]; congr 1; ext w; simp [mem_inter, mem_filter, and_comm]
        _ = ∑ y ∈ Y, ∑ w ∈ W, if y ∈ nb (remaining M A) w then 1 else 0 :=
              sum_congr rfl fun y hy => sum_congr rfl fun w hw => by simp only [hsym y hy w hw]
        _ = ∑ w ∈ W, ∑ y ∈ Y, if y ∈ nb (remaining M A) w then 1 else 0 := sum_comm
        _ = ∑ w ∈ W, (nb (remaining M A) w ∩ Y).card := sum_congr rfl fun w _ => by
              rw [← sum_filter, card_eq_sum_ones]; congr 1; ext y; simp [mem_inter, mem_filter, and_comm]
        _ = eRYW := by
              rw [sa0_sum_W hws_inj hWeq]; dsimp only [eRYW]; rw [sa0_sum_fin5]
    have hle : ∀ y ∈ Y, (nb (remaining M A) y ∩ W).card ≤ rdeg M A y - 1 := fun y hy => by
      have hnb : (nb (remaining M A) y).card = rdeg M A y := nb_card (fun e he => pair2 (mem_sdiff.mp he).1) y
      have hxin : x ∈ nb (remaining M A) y := by rw [mem_nb, Finset.pair_comm]; exact mem_nb.mp (hYeq ▸ hy)
      have hc := card_le_card (insert_subset hxin inter_subset_left : insert x (nb (remaining M A) y ∩ W) ⊆ nb (remaining M A) y)
      rw [card_insert_of_notMem (fun h => hxW (mem_inter.mp h).2), hnb] at hc; omega
    have hsum := sum_le_sum hle; rw [h2] at hsum; omega
  have hY_ac_P : P ≤ ∑ y ∈ Y, ac A y := by
    have h2 : ∑ y ∈ Y, (AF4Y.filter fun q => y ∈ q.1).card = P := by
      rw [← sum_inter_incidence AF4Y Prod.fst Y, sum_congr rfl hAF4Y_card1, sum_const, smul_eq_mul, mul_one, hAF4Y_eq_P]
    rw [← h2]
    exact sum_le_sum fun y _ => card_le_card fun q hq =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
  have hY_td_sum : (24 - P) + tY_U3 ≤ ∑ y ∈ Y, td M y := by
    have hdisj : Disjoint RF4 RU3 := disjoint_left.mpr fun T h1 h2 =>
      disjoint_left.mp hFU.1 (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hpt : ∀ y ∈ Y, (RF4.filter fun T => y ∈ T.1).card + (RU3.filter fun T => y ∈ T.1).card ≤ td M y := fun y _ => by
      rw [← ti_card]
      have hsub : (RF4.filter fun T => y ∈ T.1) ∪ (RU3.filter fun T => y ∈ T.1) ⊆ ti (M := M) y :=
        union_subset (fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2⟩)
                     (fun T hT => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2⟩)
      have := card_le_card hsub
      rw [card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))] at this; exact this
    have h1 : ∑ y ∈ Y, (RF4.filter fun T => y ∈ T.1).card = 24 - P := by
      rw [← sum_inter_incidence RF4 Subtype.val Y, hF4_Y_sum]
    have h2 : ∑ y ∈ Y, (RU3.filter fun T => y ∈ T.1).card = tY_U3 := by
      rw [← sum_inter_incidence RU3 Subtype.val Y]
      have hgrp := sum_group_colors (Triples M).attach U3 c (fun T => (T.1 ∩ Y).card)
      rw [← hgrp]
      dsimp only [U3, tY_U3, cblk]
      rw [sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
          sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]; omega
    have hsum := sum_le_sum hpt; rw [sum_add_distrib, h1, h2] at hsum; exact hsum
  have hY66 : ∑ y ∈ Y, (rdeg M A y + td M y + (used c A y).card) ≤ 66 := by
    calc ∑ y ∈ Y, (rdeg M A y + td M y + (used c A y).card)
        ≤ ∑ _y ∈ Y, 11 := sum_le_sum fun y _ => by
          have hdb := d_bound hM y; have hsp := residual_split hA y; have huc := used_card hc hA y; omega
      _ = 66 := by rw [sum_const, smul_eq_mul, hYcard]
  have hhb : tY_U3 + covSum ≤ 12 + P - eRYW := by
    rw [sum_add_distrib, sum_add_distrib] at hY66; omega
  have hY_pd2 : 2 * (24 + covSum) + 2 * (6 + eRYW) ≤ 66 + ∑ y ∈ Y, pd M y := by
    have hpt : ∀ y ∈ Y, 2 * (used c A y).card + 2 * rdeg M A y ≤ 11 + pd M y := fun y _ => by
      have hdb := d_bound hM y; have hsp := residual_split hA y; have huc := used_card hc hA y; omega
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, smul_eq_mul, hYcard] at hsum
    omega
  exact ⟨hY15, hS8_28, hF4_Y_sum, hhb, hY_used, hY_rdeg, hY_ac_P, hY_pd2⟩
lemma subA0_evalCsz_bounds {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hYcard : Y.card = 6) (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {B0 : ↑(Triples M)} {col : I} (hB0c : c B0 = col)
    {badE fM wMask f0 f1 f2 f3 f4 : Nat}
    (hcsz_le4 : csz c col ≤ 4) (hcsz_ge1 : 1 ≤ csz c col)
    (hcsz4_W : csz c col = 4 → x ∈ B0.1 ∧ ws 3 ∈ B0.1 ∧ ws 4 ∈ B0.1)
    (hfM_sub : sub5 fM wMask = true)
    (hfM_in : ∀ k : Fin 5, bit fM k.1 = true → ∃ T ∈ cblk c col, T ≠ B0 ∧ ws k ∈ T.1)
    (hT_ok : ∀ T ∈ cblk c col, T ≠ B0 →
      x ∉ T.1 ∧
      (let m := b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4 +
                b2n (decide (ws 3 ∈ T.1)) * 8 + b2n (decide (ws 4 ∈ T.1)) * 16
       m ≤ 31 ∧ sub5 m wMask = true ∧ disj10 (maskToForb m) badE = true ∧
       pop5 m ≤ 4 ∧ 3 - pop5 m ≤ minFree5 m f0 f1 f2 f3 f4 ∧
       pop5 m = (T.1 ∩ W).card ∧
       pop5 (and5 m 25) = (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card ∧
       3 - pop5 m ≤ (T.1 ∩ Y).card ∧
       3 - pop5 (and5 m 25) ≤ (T.1 ∩ (Y ∪ {ws 1, ws 2})).card)) :
    let exS := (cblk c col).erase B0
    let yEx := ∑ T ∈ exS, (T.1 ∩ Y).card
    let c2Ex := ∑ T ∈ exS, (T.1 ∩ Y).card.choose 2
    let s8Ex := ∑ T ∈ exS, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2
    let cszV := csz c col
    let res :=
      if cszV == 1 then (true, 0, 3) else if cszV == 4 then (true, 6, 3)
      else if cszV == 2 then let r := extraTripleInfo badE fM wMask f0 f1 f2 f3 f4; (r.1, 3 - r.2.1, r.2.2)
      else extraTripleInfo3 badE fM wMask f0 f1 f2 f3 f4
    let c2ExOf (y : Nat) : Nat := if cszV == 1 then 0 else if cszV == 4 then 3 else if cszV == 2 then c2 y else minC2_2 y
    let c2ExS8Of (y b034 : Nat) : Nat :=
      if cszV == 1 then 0 else if cszV == 4 then 3 else if cszV == 2 then c2 (maxN y (3 - b034)) else minC2_2 (maxN y (6 - b034))
    res.1 = true ∧ res.2.1 ≤ yEx ∧ yEx ≤ (if cszV == 1 then 0 else if cszV == 2 then 4 else 6) ∧
    c2ExOf yEx ≤ c2Ex ∧ c2ExS8Of yEx res.2.2 ≤ s8Ex ∧
    (∀ y', y' ≤ yEx → c2ExOf y' ≤ c2Ex ∧ c2ExS8Of y' res.2.2 ≤ s8Ex) := by
  intro exS yEx c2Ex s8Ex cszV res c2ExOf c2ExS8Of
  have hB0m : B0 ∈ cblk c col := mem_filter.mpr ⟨mem_attach _ _, hB0c⟩
  have hexS_card : exS.card = cszV - 1 := by
    dsimp only [exS, cszV, csz]; rw [card_erase_of_mem hB0m]
  have hyEx_le6 : yEx ≤ 6 := by
    have hdisj : (exS : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1 ∩ Y) := fun a ha b hb hab => by
      change Disjoint _ _; rw [disjoint_left]; intro v h1 h2
      exact hc a b hab ⟨v, mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩⟩
        ((mem_filter.mp (mem_erase.mp ha).2).2.trans (mem_filter.mp (mem_erase.mp hb).2).2.symm)
    have hbi : yEx = (exS.biUnion fun T => T.1 ∩ Y).card := (card_biUnion hdisj).symm
    rw [hbi, ← hYcard]; exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  have hcsz_cases : cszV = 1 ∨ cszV = 2 ∨ cszV = 3 ∨ cszV = 4 := by omega
  rcases hcsz_cases with h1 | h2 | h3 | h4
  · have hemp : exS = ∅ := card_eq_zero.mp (by rw [hexS_card, h1])
    have hy0 : yEx = 0 := by dsimp only [yEx]; rw [hemp, sum_empty]
    dsimp only [res, c2ExOf, c2ExS8Of]; rw [h1]; simp [hy0]
  · have hc1 : exS.card = 1 := by rw [hexS_card, h2]
    obtain ⟨T, hTeq⟩ := card_eq_one.mp hc1
    have hTm : T ∈ exS := hTeq ▸ mem_singleton_self T
    have hTne : T ≠ B0 := (mem_erase.mp hTm).1
    have hTcb : T ∈ cblk c col := (mem_erase.mp hTm).2
    have hTok := hT_ok T hTcb hTne
    set m := b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4 +
             b2n (decide (ws 3 ∈ T.1)) * 8 + b2n (decide (ws 4 ∈ T.1)) * 16
    have hm_bit : ∀ k : Fin 5, bit m k.1 = decide (ws k ∈ T.1) := fun k => by
      have hb := sa0_bit_mk5 (decide (ws 0 ∈ T.1)) (decide (ws 1 ∈ T.1)) (decide (ws 2 ∈ T.1)) (decide (ws 3 ∈ T.1)) (decide (ws 4 ∈ T.1))
      fin_cases k; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2.1; exact hb.2.2.2.2.1; exact hb.2.2.2.2.2
    have hfM_m : sub5 fM m = true := by
      have hsub : ∀ k : Fin 5, bit fM k.1 = true → bit m k.1 = true := fun k hk => by
        obtain ⟨U, hUcb, hUne, hUk⟩ := hfM_in k hk
        have hUT : U = T := mem_singleton.mp (hTeq ▸ mem_erase.mpr ⟨hUne, hUcb⟩)
        rw [hm_bit k, decide_eq_true (hUT ▸ hUk)]
      unfold sub5
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      have hb : ∀ k : Fin 5, bit fM k.1 = false ∨ bit m k.1 = true := fun k => by
        cases h : bit fM k.1; left; rfl; right; exact hsub k h
      exact ⟨⟨⟨⟨hb 0, hb 1⟩, hb 2⟩, hb 3⟩, hb 4⟩
    have hinfo := extraTripleInfo_sound hTok.2.1 hfM_m hTok.2.2.1 hTok.2.2.2.1 hTok.2.2.2.2.1 hTok.2.2.2.2.2.1
    have hyEx_eq : yEx = (T.1 ∩ Y).card := by dsimp only [yEx]; rw [hTeq, sum_singleton]
    have hc2Ex_eq : c2Ex = (T.1 ∩ Y).card.choose 2 := by dsimp only [c2Ex]; rw [hTeq, sum_singleton]
    have hs8Ex_eq : s8Ex = (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2 := by dsimp only [s8Ex]; rw [hTeq, sum_singleton]
    have hy_le4 : (T.1 ∩ Y).card ≤ 4 :=
      (card_le_card inter_subset_left).trans (QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1))
    have hY_le_S8 : (T.1 ∩ Y).card ≤ (T.1 ∩ (Y ∪ {ws 1, ws 2})).card :=
      card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_union_left _ (mem_inter.mp hv).2⟩
    dsimp only [res, c2ExOf, c2ExS8Of]
    dsimp only at hinfo hTok
    dsimp only [m] at hinfo hTok
    rw [h2]
    simp only [show (2 == 1) = false by decide, show (2 == 4) = false by decide, show (2 == 2) = true by decide, ↓reduceIte]
    have hle_y : 3 - (extraTripleInfo badE fM wMask f0 f1 f2 f3 f4).2.1 ≤ (T.1 ∩ Y).card := by
      have h1' := hinfo.2.1; have h2' := hTok.2.2.2.2.2.2.2.2.1; clear * - h1' h2'; omega
    have hle_s8 : 3 - (extraTripleInfo badE fM wMask f0 f1 f2 f3 f4).2.2 ≤ (T.1 ∩ (Y ∪ {ws 1, ws 2})).card := by
      have h1' := hinfo.2.2; have h2' := hTok.2.2.2.2.2.2.2.2.2; clear * - h1' h2'; omega
    refine ⟨hinfo.1, by rw [hyEx_eq]; exact hle_y, by rw [hyEx_eq]; exact hy_le4,
      by rw [hyEx_eq, hc2Ex_eq, sa0_c2_eq_choose]; exact le_rfl,
      by rw [hyEx_eq, hs8Ex_eq, ← sa0_c2_eq_choose]; apply c2_mono; rw [maxN_eq]; exact max_le hY_le_S8 hle_s8,
      fun y' hy' => ⟨by rw [hc2Ex_eq, ← sa0_c2_eq_choose]; apply c2_mono; rw [← hyEx_eq]; exact hy',
        by rw [hs8Ex_eq, ← sa0_c2_eq_choose]; apply c2_mono; rw [maxN_eq]; exact max_le ((hy'.trans_eq hyEx_eq).trans hY_le_S8) hle_s8⟩⟩
  · have hc2 : exS.card = 2 := by rw [hexS_card, h3]
    obtain ⟨T1, T2, hT12, hTeq⟩ := card_eq_two.mp hc2
    have hT1m : T1 ∈ exS := hTeq ▸ by simp
    have hT2m : T2 ∈ exS := hTeq ▸ by simp
    have hT1ok := hT_ok T1 (mem_erase.mp hT1m).2 (mem_erase.mp hT1m).1
    have hT2ok := hT_ok T2 (mem_erase.mp hT2m).2 (mem_erase.mp hT2m).1
    set m1 := b2n (decide (ws 0 ∈ T1.1)) + b2n (decide (ws 1 ∈ T1.1)) * 2 + b2n (decide (ws 2 ∈ T1.1)) * 4 +
              b2n (decide (ws 3 ∈ T1.1)) * 8 + b2n (decide (ws 4 ∈ T1.1)) * 16
    set m2 := b2n (decide (ws 0 ∈ T2.1)) + b2n (decide (ws 1 ∈ T2.1)) * 2 + b2n (decide (ws 2 ∈ T2.1)) * 4 +
              b2n (decide (ws 3 ∈ T2.1)) * 8 + b2n (decide (ws 4 ∈ T2.1)) * 16
    have hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ T1.1) := fun k => by
      have hb := sa0_bit_mk5 (decide (ws 0 ∈ T1.1)) (decide (ws 1 ∈ T1.1)) (decide (ws 2 ∈ T1.1)) (decide (ws 3 ∈ T1.1)) (decide (ws 4 ∈ T1.1))
      fin_cases k; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2.1; exact hb.2.2.2.2.1; exact hb.2.2.2.2.2
    have hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ T2.1) := fun k => by
      have hb := sa0_bit_mk5 (decide (ws 0 ∈ T2.1)) (decide (ws 1 ∈ T2.1)) (decide (ws 2 ∈ T2.1)) (decide (ws 3 ∈ T2.1)) (decide (ws 4 ∈ T2.1))
      fin_cases k; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2.1; exact hb.2.2.2.2.1; exact hb.2.2.2.2.2
    have hdisj12 : and5 m1 m2 = 0 := by
      have hno : ∀ k : Fin 5, (bit m1 k.1 && bit m2 k.1) = false := fun k => by
        rw [hm1_bit k, hm2_bit k]; cases h1' : decide (ws k ∈ T1.1); rfl
        cases h2' : decide (ws k ∈ T2.1); rfl
        exfalso; exact hc T1 T2 hT12 ⟨ws k, mem_inter.mpr ⟨of_decide_eq_true h1', of_decide_eq_true h2'⟩⟩
          ((mem_filter.mp (mem_erase.mp hT1m).2).2.trans (mem_filter.mp (mem_erase.mp hT2m).2).2.symm)
      unfold and5
      have h0 : (bit m1 0 && bit m2 0) = false := hno 0
      have h1 : (bit m1 1 && bit m2 1) = false := hno 1
      have h2 : (bit m1 2 && bit m2 2) = false := hno 2
      have h3 : (bit m1 3 && bit m2 3) = false := hno 3
      have h4 : (bit m1 4 && bit m2 4) = false := hno 4
      rw [h0, h1, h2, h3, h4]; rfl
    have hinfo := extraTripleInfo3_sound hfM_sub hT1ok.2.1 hT2ok.2.1 hdisj12
      hT1ok.2.2.1 hT2ok.2.2.1 hT1ok.2.2.2.1 hT2ok.2.2.2.1 hT1ok.2.2.2.2.1 hT2ok.2.2.2.2.1
      hT1ok.2.2.2.2.2.1 hT2ok.2.2.2.2.2.1
    have hyEx_eq : yEx = (T1.1 ∩ Y).card + (T2.1 ∩ Y).card := by dsimp only [yEx]; rw [hTeq, sum_pair hT12]
    have hc2Ex_eq : c2Ex = (T1.1 ∩ Y).card.choose 2 + (T2.1 ∩ Y).card.choose 2 := by dsimp only [c2Ex]; rw [hTeq, sum_pair hT12]
    have hs8Ex_eq : s8Ex = (T1.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2 + (T2.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2 := by
      dsimp only [s8Ex]; rw [hTeq, sum_pair hT12]
    have h1_le : (T1.1 ∩ Y).card ≤ (T1.1 ∩ (Y ∪ {ws 1, ws 2})).card :=
      card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_union_left _ (mem_inter.mp hv).2⟩
    have h2_le : (T2.1 ∩ Y).card ≤ (T2.1 ∩ (Y ∪ {ws 1, ws 2})).card :=
      card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_union_left _ (mem_inter.mp hv).2⟩
    dsimp only [res, c2ExOf, c2ExS8Of]
    dsimp only at hinfo hT1ok hT2ok
    dsimp only [m1, m2] at hinfo hT1ok hT2ok
    rw [h3]
    simp only [show (3 == 1) = false by decide, show (3 == 4) = false by decide, show (3 == 2) = false by decide, ↓reduceIte]
    have hle_y : (extraTripleInfo3 badE fM wMask f0 f1 f2 f3 f4).2.1 ≤ (T1.1 ∩ Y).card + (T2.1 ∩ Y).card := by
      have h1' := hinfo.2.1; have ha := hT1ok.2.2.2.2.2.2.2.2.1; have hb := hT2ok.2.2.2.2.2.2.2.2.1; clear * - h1' ha hb; omega
    have hle_s8 : 6 - (extraTripleInfo3 badE fM wMask f0 f1 f2 f3 f4).2.2 ≤
        (T1.1 ∩ (Y ∪ {ws 1, ws 2})).card + (T2.1 ∩ (Y ∪ {ws 1, ws 2})).card := by
      have h1' := hinfo.2.2; have ha := hT1ok.2.2.2.2.2.2.2.2.2; have hb := hT2ok.2.2.2.2.2.2.2.2.2; clear * - h1' ha hb; omega
    refine ⟨hinfo.1, by rw [hyEx_eq]; exact hle_y, hyEx_le6,
      by rw [hyEx_eq, hc2Ex_eq, ← sa0_c2_eq_choose, ← sa0_c2_eq_choose]; exact minC2_2_le _ _,
      by rw [hyEx_eq, hs8Ex_eq, ← sa0_c2_eq_choose, ← sa0_c2_eq_choose]
         exact (minC2_2_mono (by rw [maxN_eq]; exact max_le (Nat.add_le_add h1_le h2_le) hle_s8)).trans (minC2_2_le _ _),
      fun y' hy' => ⟨by rw [hc2Ex_eq, ← sa0_c2_eq_choose, ← sa0_c2_eq_choose]
                        exact (minC2_2_mono (by rw [← hyEx_eq]; exact hy')).trans (minC2_2_le _ _),
        by rw [hs8Ex_eq, ← sa0_c2_eq_choose, ← sa0_c2_eq_choose]
           exact (minC2_2_mono (by rw [maxN_eq]; exact max_le ((hy'.trans_eq hyEx_eq).trans (Nat.add_le_add h1_le h2_le)) hle_s8)).trans (minC2_2_le _ _)⟩⟩
  ·
    have hB0_34 := hcsz4_W h4
    have hc3 : exS.card = 3 := by rw [hexS_card, h4]
    obtain ⟨T1, T2, T3, h12, h13, h23, hTeq⟩ := card_eq_three.mp hc3
    have hT1m : T1 ∈ exS := hTeq ▸ by simp
    have hT2m : T2 ∈ exS := hTeq ▸ by simp
    have hT3m : T3 ∈ exS := hTeq ▸ by simp
    have hdisj_B0 : ∀ T ∈ exS, Disjoint T.1 ({x, ws 3, ws 4} : B) := fun T hT => disjoint_left.mpr fun v hvT hv3 => by
      have hvB0 : v ∈ B0.1 := by rcases (show v = x ∨ v = ws 3 ∨ v = ws 4 by simpa using hv3) with rfl | rfl | rfl <;> [exact hB0_34.1; exact hB0_34.2.1; exact hB0_34.2.2]
      exact hc T B0 (mem_erase.mp hT).1 ⟨v, mem_inter.mpr ⟨hvT, hvB0⟩⟩ ((mem_filter.mp (mem_erase.mp hT).2).2.trans hB0c.symm)
    have hsub9 : ∀ T ∈ exS, T.1 ⊆ Y ∪ {ws 0, ws 1, ws 2} := fun T hT v hvT => by
      have hd := disjoint_left.mp (hdisj_B0 T hT) hvT
      have hvm : v ∈ insert x Y ∪ W := hun_V ▸ mem_univ v
      rcases mem_union.mp hvm with h1' | hW'
      · rcases mem_insert.mp h1' with rfl | hY'
        · exact (hd (by simp)).elim
        · exact mem_union_left _ hY'
      · rw [hWeq] at hW'
        rcases (show v = ws 0 ∨ v = ws 1 ∨ v = ws 2 ∨ v = ws 3 ∨ v = ws 4 by simpa using hW') with rfl | rfl | rfl | rfl | rfl
        · exact mem_union_right _ (by simp)
        · exact mem_union_right _ (by simp)
        · exact mem_union_right _ (by simp)
        · exact (hd (by simp)).elim
        · exact (hd (by simp)).elim
    have hdisj_ex : (exS : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := fun a ha b hb hab => by
      change Disjoint _ _; rw [disjoint_left]; intro v h1' h2'
      exact hc a b hab ⟨v, mem_inter.mpr ⟨h1', h2'⟩⟩
        ((mem_filter.mp (mem_erase.mp ha).2).2.trans (mem_filter.mp (mem_erase.mp hb).2).2.symm)
    have hU9_card : (Y ∪ ({ws 0, ws 1, ws 2} : B)).card = 9 := by
      have hd : Disjoint Y ({ws 0, ws 1, ws 2} : B) := disjoint_left.mpr fun v hv h012 => by
        have hw : v ∈ W := by rw [hWeq]; rcases (show v = ws 0 ∨ v = ws 1 ∨ v = ws 2 by simpa using h012) with rfl | rfl | rfl <;> simp
        exact disjoint_left.mp hdisj_YW hv hw
      rw [card_union_of_disjoint hd, hYcard,
          card_insert_of_notMem (by simp [hws_inj.ne (by decide : (0 : Fin 5) ≠ 1), hws_inj.ne (by decide : (0 : Fin 5) ≠ 2)]),
          card_pair (hws_inj.ne (by decide : (1 : Fin 5) ≠ 2))]
    have hbi_ge9 : 9 ≤ (exS.biUnion fun T => T.1).card := by
      rw [card_biUnion hdisj_ex]
      calc 9 = ∑ _T ∈ exS, 3 := by rw [sum_const, smul_eq_mul, hc3]
        _ ≤ ∑ T ∈ exS, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
    have hbi_eq : exS.biUnion (fun T => T.1) = Y ∪ {ws 0, ws 1, ws 2} :=
      eq_of_subset_of_card_le (biUnion_subset.mpr hsub9) (by rw [hU9_card]; exact hbi_ge9)
    have hyEx_eq6 : yEx = 6 := by
      have hdisjY : (exS : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1 ∩ Y) := fun a ha b hb hab =>
        (hdisj_ex ha hb hab).mono inter_subset_left inter_subset_left
      have hbiY : exS.biUnion (fun T => T.1 ∩ Y) = Y := by
        ext v; simp only [mem_biUnion, mem_inter]
        constructor
        · rintro ⟨_, _, _, hvY⟩; exact hvY
        · intro hvY
          have hvm : v ∈ exS.biUnion (fun T => T.1) := hbi_eq.symm ▸ mem_union_left _ hvY
          obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hvm
          exact ⟨T, hT, hvT, hvY⟩
      dsimp only [yEx]; rw [← card_biUnion hdisjY, hbiY, hYcard]
    have hc2_ge3 : 3 ≤ c2Ex := by
      have hsum : (T1.1 ∩ Y).card + (T2.1 ∩ Y).card + (T3.1 ∩ Y).card = 6 := by
        have : yEx = (T1.1 ∩ Y).card + (T2.1 ∩ Y).card + (T3.1 ∩ Y).card := by
          dsimp only [yEx]; rw [hTeq, sum_insert (by simp [h12, h13]), sum_pair h23]; omega
        omega
      have hc2_eq : c2Ex = (T1.1 ∩ Y).card.choose 2 + (T2.1 ∩ Y).card.choose 2 + (T3.1 ∩ Y).card.choose 2 := by
        dsimp only [c2Ex]; rw [hTeq, sum_insert (by simp [h12, h13]), sum_pair h23]; omega
      have h1' := (sa0_c2_linear_ineq (T1.1 ∩ Y).card).1
      have h2' := (sa0_c2_linear_ineq (T2.1 ∩ Y).card).1
      have h3' := (sa0_c2_linear_ineq (T3.1 ∩ Y).card).1
      omega
    have hs8_ge3 : 3 ≤ s8Ex := hc2_ge3.trans (sum_le_sum fun T _ => by
      rw [← sa0_c2_eq_choose, ← sa0_c2_eq_choose]
      exact c2_mono (card_le_card fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_union_left _ (mem_inter.mp hv).2⟩))
    dsimp only [res, c2ExOf, c2ExS8Of]; rw [h4]
    exact ⟨rfl, by simp [hyEx_eq6], by simp [hyEx_eq6], by simpa using hc2_ge3, by simpa using hs8_ge3, fun _ _ => ⟨by simpa using hc2_ge3, by simpa using hs8_ge3⟩⟩
lemma sa0_disj10_of {a b : Nat}
    (h0 : (bit a 0 && bit b 0) = false) (h1 : (bit a 1 && bit b 1) = false)
    (h2 : (bit a 2 && bit b 2) = false) (h3 : (bit a 3 && bit b 3) = false)
    (h4 : (bit a 4 && bit b 4) = false) (h5 : (bit a 5 && bit b 5) = false)
    (h6 : (bit a 6 && bit b 6) = false) (h7 : (bit a 7 && bit b 7) = false)
    (h8 : (bit a 8 && bit b 8) = false) (h9 : (bit a 9 && bit b 9) = false) :
    disj10 a b = true := by
  unfold disj10; rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; rfl
set_option maxHeartbeats 1200000 in
lemma subA0_exactF4S8_bound (hDp : DpA0E0Ok) {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i) {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hYcard : Y.card = 6) (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    (hA0 : (({x, ws 0} : B), is 0) ∈ A)
    (hF0_12 : ∀ f : I, f ∉ used c A x → f ∈ used c A (ws 1) ∧ f ∈ used c A (ws 2))
    (hF4_sub_Y : ∀ y ∈ Y, a1a0_F4 M c A x p0 ⊆ used c A y)
    (hnoAY : ∀ q ∈ A, q.2 ∈ a1a0_F4 M c A x p0 → ¬ q.1 ⊆ Y)
    (hno_xY : ∀ y ∈ Y, ∀ q ∈ A, ¬ (x ∈ q.1 ∧ y ∈ q.1))
    {pz0 pz1 pz2 pz3 pz4 tdF0 tdF1 tdF2 tdF3 tdF4 badE curMR curMc rWMax2 yRem s8Rem : Nat}
    (hpz : ∀ k : Fin 5,
      (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card =
        match k.1 with | 0 => pz0 | 1 => pz1 | 2 => pz2 | 3 => pz3 | _ => pz4)
    (htdF : ∀ k : Fin 5,
      (((Triples M).attach.filter fun T => c T ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ T.1).card) ≤
        match k.1 with | 0 => tdF0 | 1 => tdF1 | 2 => tdF2 | 3 => tdF3 | _ => tdF4)
    (hbadE_T : ∀ (T : ↑(Triples M)), c T ∈ a1a0_F4 M c A x p0 → ∀ (a b : Fin 5), a ≠ b → ws a ∈ T.1 → ws b ∈ T.1 → bit badE (edgeIdx a.1 b.1) = false)
    (hbadE_F0 : ∀ a b : Fin 5, a ≠ b → (∃ q ∈ A, q.2 ∉ used c A x ∧ q.1 = {ws a, ws b}) → bit badE (edgeIdx a.1 b.1) = false)
    (h34_no_pair : ∀ T : ↑(Triples M), c T = is 0 → (T.1 ∩ ({ws 3, ws 4} : B)).card ≤ 1)
    (hmc : ∀ f ∈ a1a0_F4 M c A x p0, csz c f ≤ curMc)
    (hmc3 : curMc ≤ 3)
    (hR_le : ∑ f ∈ a1a0_F4 M c A x p0, csz c f ≤ curMR)
    (hrW_le : (A.filter fun q => q.2 ∉ used c A x ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).card ≤ rWMax2)
    (hs8_lt50 : s8Rem < 50)
    (hq4_le_yRem : ∑ T ∈ (Triples M).attach.filter (fun T => c T ∈ a1a0_F4 M c A x p0), (T.1 ∩ Y).card.choose 2 ≤ yRem)
    (hs8_le_s8Rem :
      (∑ T ∈ (Triples M).attach.filter (fun T => c T ∈ a1a0_F4 M c A x p0), (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) +
      (A.filter fun q => q.2 ∉ used c A x ∧ q.1 = {ws 1, ws 2}).card ≤ s8Rem) :
    exactF4S8 pz0 pz1 pz2 pz3 pz4 tdF0 tdF1 tdF2 tdF3 tdF4 badE curMR curMc rWMax2 yRem s8Rem ≤
      ∑ T ∈ (Triples M).attach.filter (fun T => c T ∈ a1a0_F4 M c A x p0), (T.1 ∩ Y).card.choose 2 := by
  let F4 := a1a0_F4 M c A x p0
  let F0 := (univ : Finset I) \ used c A x
  let S8 : B := Y ∪ {ws 1, ws 2}
  let RF4 := (Triples M).attach.filter fun T => c T ∈ F4
  obtain ⟨f1, f2, f3, hf12, hf13, hf23, hF0_eq⟩ := sa0_F0_card3 his_inj hux
  have hi0_in_ux : is 0 ∈ used c A x := by rw [hux]; simp
  have hf_not_ux : ∀ f ∈ F0, f ∉ used c A x := fun f hf => (mem_sdiff.mp hf).2
  have hf1_F0 : f1 ∈ F0 := by dsimp only [F0]; rw [hF0_eq]; simp
  have hf2_F0 : f2 ∈ F0 := by dsimp only [F0]; rw [hF0_eq]; simp
  have hf3_F0 : f3 ∈ F0 := by dsimp only [F0]; rw [hF0_eq]; simp
  have hf1_ne0 : f1 ≠ is 0 := fun h => hf_not_ux f1 hf1_F0 (h ▸ hi0_in_ux)
  have hf2_ne0 : f2 ≠ is 0 := fun h => hf_not_ux f2 hf2_F0 (h ▸ hi0_in_ux)
  have hf3_ne0 : f3 ≠ is 0 := fun h => hf_not_ux f3 hf3_F0 (h ▸ hi0_in_ux)
  have hF4_eq : F4 = {is 0, f1, f2, f3} := by
    dsimp only [F4, a1a0_F4]; rw [hp0_eq, hF0_eq]
  have hi0_F4 : is 0 ∈ F4 := by rw [hF4_eq]; simp
  have hf1_F4 : f1 ∈ F4 := by rw [hF4_eq]; simp
  have hf2_F4 : f2 ∈ F4 := by rw [hF4_eq]; simp
  have hf3_F4 : f3 ∈ F4 := by rw [hF4_eq]; simp
  have hsum4 : ∀ g : I → Nat, ∑ f ∈ F4, g f = g (is 0) + g f1 + g f2 + g f3 := fun g => by
    rw [hF4_eq, sum_insert (by simp [hf1_ne0.symm, hf2_ne0.symm, hf3_ne0.symm]),
        sum_insert (by simp [hf12, hf13]), sum_pair hf23]; omega
  let tMask := b2n (0 < tdF0) + b2n (0 < tdF1) * 2 + b2n (0 < tdF2) * 4 + b2n (0 < tdF3) * 8 + b2n (0 < tdF4) * 16
  have htMask_bit : ∀ k : Fin 5, bit tMask k.1 = decide (0 < match k.1 with | 0 => tdF0 | 1 => tdF1 | 2 => tdF2 | 3 => tdF3 | _ => tdF4) := fun k => by
    have hb := sa0_bit_mk5 (decide (0 < tdF0)) (decide (0 < tdF1)) (decide (0 < tdF2)) (decide (0 < tdF3)) (decide (0 < tdF4))
    fin_cases k; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2.1; exact hb.2.2.2.2.1; exact hb.2.2.2.2.2
  have hT_sub_tMask : ∀ (T : ↑(Triples M)) (f : I), f ∈ F4 → c T = f →
      let m := b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4 +
               b2n (decide (ws 3 ∈ T.1)) * 8 + b2n (decide (ws 4 ∈ T.1)) * 16
      m ≤ 31 ∧ sub5 m tMask = true ∧ disj10 (maskToForb m) badE = true ∧
      pop5 m = (T.1 ∩ W).card ∧
      pop5 (and5 m 25) = (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card := fun T f hf hTc => by
    have hb := sa0_bit_mk5 (decide (ws 0 ∈ T.1)) (decide (ws 1 ∈ T.1)) (decide (ws 2 ∈ T.1)) (decide (ws 3 ∈ T.1)) (decide (ws 4 ∈ T.1))
    set m := b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4 +
             b2n (decide (ws 3 ∈ T.1)) * 8 + b2n (decide (ws 4 ∈ T.1)) * 16
    have hm_bit : ∀ k : Fin 5, bit m k.1 = decide (ws k ∈ T.1) := fun k => by
      fin_cases k; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2.1; exact hb.2.2.2.2.1; exact hb.2.2.2.2.2
    have hsub : sub5 m tMask = true := by
      unfold sub5; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      have hk : ∀ k : Fin 5, bit m k.1 = false ∨ bit tMask k.1 = true := fun k => by
        rw [hm_bit k, htMask_bit k]
        by_cases hwk : ws k ∈ T.1
        · right; apply decide_eq_true
          have hpos' : 0 < (RF4.filter fun U => ws k ∈ U.1).card :=
            card_pos.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, hTc ▸ hf⟩, hwk⟩⟩
          have hle' := htdF k
          have heq' : (RF4.filter fun U => ws k ∈ U.1) = (Triples M).attach.filter fun U => c U ∈ F4 ∧ ws k ∈ U.1 := by
            ext U; simp [RF4, mem_filter, and_assoc]
          rw [heq'] at hpos'; exact lt_of_lt_of_le hpos' hle'
        · left; exact decide_eq_false hwk
      exact ⟨⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩, hk 4⟩
    have hdisj : disj10 (maskToForb m) badE = true := by
      have hne_edge : ∀ a b : Fin 5, a ≠ b → bit m a.1 = true → bit m b.1 = true → bit badE (edgeIdx a.1 b.1) = false := fun a b hab ha hb' =>
        hbadE_T T (hTc ▸ hf) a b hab (of_decide_eq_true (hm_bit a ▸ ha)) (of_decide_eq_true (hm_bit b ▸ hb'))
      have hm_lt : m < 32 := hb.1
      have hmF : ∀ x : Fin 32,
          bit (maskToForb x.1) 0 = (bit x.1 0 && bit x.1 1) ∧
          bit (maskToForb x.1) 1 = (bit x.1 0 && bit x.1 2) ∧
          bit (maskToForb x.1) 2 = (bit x.1 0 && bit x.1 3) ∧
          bit (maskToForb x.1) 3 = (bit x.1 0 && bit x.1 4) ∧
          bit (maskToForb x.1) 4 = (bit x.1 1 && bit x.1 2) ∧
          bit (maskToForb x.1) 5 = (bit x.1 1 && bit x.1 3) ∧
          bit (maskToForb x.1) 6 = (bit x.1 1 && bit x.1 4) ∧
          bit (maskToForb x.1) 7 = (bit x.1 2 && bit x.1 3) ∧
          bit (maskToForb x.1) 8 = (bit x.1 2 && bit x.1 4) ∧
          bit (maskToForb x.1) 9 = (bit x.1 3 && bit x.1 4) := by decide
      have hmFm := hmF ⟨m, hm_lt⟩
      dsimp only at hmFm
      have he : ∀ (a b : Fin 5) (e : Nat), a ≠ b → e = edgeIdx a.1 b.1 →
          bit (maskToForb m) e = (bit m a.1 && bit m b.1) → (bit (maskToForb m) e && bit badE e) = false := fun a b e hab heq hbf => by
        rw [hbf]; cases ha : bit m a.1; rfl; cases hb' : bit m b.1; rfl
        rw [heq, hne_edge a b hab ha hb']; rfl
      exact sa0_disj10_of
        (he 0 1 0 (by decide) rfl hmFm.1) (he 0 2 1 (by decide) rfl hmFm.2.1)
        (he 0 3 2 (by decide) rfl hmFm.2.2.1) (he 0 4 3 (by decide) rfl hmFm.2.2.2.1)
        (he 1 2 4 (by decide) rfl hmFm.2.2.2.2.1) (he 1 3 5 (by decide) rfl hmFm.2.2.2.2.2.1)
        (he 1 4 6 (by decide) rfl hmFm.2.2.2.2.2.2.1) (he 2 3 7 (by decide) rfl hmFm.2.2.2.2.2.2.2.1)
        (he 2 4 8 (by decide) rfl hmFm.2.2.2.2.2.2.2.2.1) (he 3 4 9 (by decide) rfl hmFm.2.2.2.2.2.2.2.2.2)
    have hpop : pop5 m = (T.1 ∩ W).card := by
      have hp5 : ∀ x : Fin 32, pop5 x.1 = b2n (bit x.1 0) + b2n (bit x.1 1) + b2n (bit x.1 2) + b2n (bit x.1 3) + b2n (bit x.1 4) := by decide
      have hpe : pop5 m = b2n (bit m 0) + b2n (bit m 1) + b2n (bit m 2) + b2n (bit m 3) + b2n (bit m 4) := hp5 ⟨m, hb.1⟩
      rw [hpe, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
      have hcard : (T.1 ∩ W).card = (W.filter fun w => w ∈ T.1).card := by congr 1; ext v; simp [mem_inter, mem_filter, and_comm]
      rw [hcard, sa0_filter_W hws_inj hWeq]
    have hpop25 : pop5 (and5 m 25) = (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card := by
      have hp25 : ∀ x : Fin 32, pop5 (and5 x.1 25) = b2n (bit x.1 0) + b2n (bit x.1 3) + b2n (bit x.1 4) := by decide
      have hpe : pop5 (and5 m 25) = b2n (bit m 0) + b2n (bit m 3) + b2n (bit m 4) := hp25 ⟨m, hb.1⟩
      rw [hpe, hb.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
      have hcard : (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card = ∑ w ∈ ({ws 0, ws 3, ws 4} : B), if w ∈ T.1 then 1 else 0 := by
        rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [mem_inter, mem_filter, and_comm]
      rw [hcard, sum_insert (by simp [hws_inj.ne (by decide : (0 : Fin 5) ≠ 3), hws_inj.ne (by decide : (0 : Fin 5) ≠ 4)]),
          sum_pair (hws_inj.ne (by decide : (3 : Fin 5) ≠ 4))]
      simp only [b2n, decide_eq_true_eq]; omega
    exact ⟨by omega, hsub, hdisj, hpop, hpop25⟩
  have hcol_wt : ∀ (f : I) (hf : f ∈ F4),
      (∀ T ∈ cblk c f, (T.1 ∩ W).card ≤ maxIndepW tMask badE) ∧
      (∀ T ∈ cblk c f, (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card ≤ maxIndepW (and5 tMask 25) badE) ∧
      (∑ T ∈ cblk c f, (T.1 ∩ ({ws 1, ws 2} : B)).card ≤ pop5 (and5 tMask 6)) ∧
      (∑ T ∈ cblk c f, (T.1 ∩ ({ws 0, ws 3, ws 4} : B)).card ≤ pop5 (and5 tMask 25)) ∧
      (∑ T ∈ cblk c f, (T.1 ∩ ({ws 3, ws 4} : B)).card ≤ pop5 (and5 tMask 24)) := fun f hf => by
    have hdisj_c : (cblk c f : Set ↑(Triples M)).PairwiseDisjoint (fun T => T.1) := fun a ha b hb hab => by
      change Disjoint _ _; rw [disjoint_left]; intro v h1 h2
      exact hc a b hab ⟨v, mem_inter.mpr ⟨h1, h2⟩⟩ ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hsum_sub : ∀ (S0 : B) (mask : Nat),
        (∀ w ∈ S0, ∃ k : Fin 5, w = ws k ∧ bit mask k.1 = true) →
        (∑ T ∈ cblk c f, (T.1 ∩ S0).card) ≤ pop5 (and5 tMask mask) := fun S0 mask hS0 => by
      have hbi : ∑ T ∈ cblk c f, (T.1 ∩ S0).card = (S0.filter fun w => ∃ T ∈ cblk c f, w ∈ T.1).card := by
        rw [← card_biUnion (fun a ha b hb hab => (hdisj_c ha hb hab).mono inter_subset_left inter_subset_left)]
        congr 1; ext v; simp only [mem_biUnion, mem_inter, mem_filter]; exact ⟨fun ⟨T, hT, hvT, hvS⟩ => ⟨hvS, T, hT, hvT⟩, fun ⟨hvS, T, hT, hvT⟩ => ⟨T, hT, hvT, hvS⟩⟩
      rw [hbi]
      have hsubW : S0.filter (fun w => ∃ T ∈ cblk c f, w ∈ T.1) ⊆ W.filter (fun w => ∃ k : Fin 5, w = ws k ∧ bit (and5 tMask mask) k.1 = true) := fun v hv => by
        obtain ⟨hvS, T, hT, hvT⟩ := mem_filter.mp hv
        obtain ⟨k, rfl, hmk⟩ := hS0 v hvS
        have hwkW : ws k ∈ W := by rw [hWeq]; fin_cases k <;> simp
        refine mem_filter.mpr ⟨hwkW, k, rfl, ?_⟩
        have hpos' : 0 < (RF4.filter fun U => ws k ∈ U.1).card :=
          card_pos.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2.symm ▸ hf⟩, hvT⟩⟩
        have hle' := htdF k
        have heq' : (RF4.filter fun U => ws k ∈ U.1) = (Triples M).attach.filter fun U => c U ∈ F4 ∧ ws k ∈ U.1 := by
          ext U; simp [RF4, mem_filter, and_assoc]
        rw [heq'] at hpos'
        have htk : bit tMask k.1 = true := by rw [htMask_bit k]; exact decide_eq_true (lt_of_lt_of_le hpos' hle')
        have hand : ∀ a b : Nat, ∀ j : Fin 5, bit (and5 a b) j.1 = (bit a j.1 && bit b j.1) := fun a b j => by
          have hb := sa0_bit_mk5 (bit a 0 && bit b 0) (bit a 1 && bit b 1) (bit a 2 && bit b 2) (bit a 3 && bit b 3) (bit a 4 && bit b 4)
          unfold and5; fin_cases j; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2.1; exact hb.2.2.2.2.1; exact hb.2.2.2.2.2
        rw [hand, htk, hmk]; rfl
      refine (card_le_card hsubW).trans ?_
      rw [sa0_filter_W hws_inj hWeq]
      have hp5 : ∀ x : Nat, pop5 x = b2n (bit x 0) + b2n (bit x 1) + b2n (bit x 2) + b2n (bit x 3) + b2n (bit x 4) := fun x => by
        unfold pop5; rfl
      rw [hp5]
      have hle_k : ∀ k : Fin 5, (if ∃ j : Fin 5, ws k = ws j ∧ bit (and5 tMask mask) j.1 = true then 1 else 0) ≤
          b2n (bit (and5 tMask mask) k.1) := fun k => by
        by_cases h : bit (and5 tMask mask) k.1 = true
        · rw [if_pos ⟨k, rfl, h⟩, h]; decide
        · have hf' : bit (and5 tMask mask) k.1 = false := Bool.eq_false_iff.mpr h
          rw [if_neg (fun ⟨j, hj, hb⟩ => h (by have := hws_inj hj; subst this; exact hb)), hf']; decide
      have h0 : (if ∃ j : Fin 5, ws 0 = ws j ∧ bit (and5 tMask mask) j.1 = true then 1 else 0) ≤ b2n (bit (and5 tMask mask) 0) := hle_k 0
      have h1 : (if ∃ j : Fin 5, ws 1 = ws j ∧ bit (and5 tMask mask) j.1 = true then 1 else 0) ≤ b2n (bit (and5 tMask mask) 1) := hle_k 1
      have h2 : (if ∃ j : Fin 5, ws 2 = ws j ∧ bit (and5 tMask mask) j.1 = true then 1 else 0) ≤ b2n (bit (and5 tMask mask) 2) := hle_k 2
      have h3 : (if ∃ j : Fin 5, ws 3 = ws j ∧ bit (and5 tMask mask) j.1 = true then 1 else 0) ≤ b2n (bit (and5 tMask mask) 3) := hle_k 3
      have h4 : (if ∃ j : Fin 5, ws 4 = ws j ∧ bit (and5 tMask mask) j.1 = true then 1 else 0) ≤ b2n (bit (and5 tMask mask) 4) := hle_k 4
      have ht : ∀ (P : Prop) [Decidable P], b2n (decide P) = if P then 1 else 0 := fun P _ => by by_cases h : P <;> simp [b2n, h]
      rw [ht, ht, ht, ht, ht]
      clear * - h0 h1 h2 h3 h4; omega
    refine ⟨fun T hT => ?_, fun T hT => ?_, ?_, ?_, ?_⟩
    · have hok := hT_sub_tMask T f hf (mem_filter.mp hT).2
      rw [← hok.2.2.2.1]; exact maxIndepW_ge hok.1 hok.2.1 hok.2.2.1
    · have hok := hT_sub_tMask T f hf (mem_filter.mp hT).2
      set m := b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4 +
               b2n (decide (ws 3 ∈ T.1)) * 8 + b2n (decide (ws 4 ∈ T.1)) * 16
      have hsub25 : sub5 (and5 m 25) m = true := by
        have hd : ∀ x : Fin 32, sub5 (and5 x.1 25) x.1 = true := by decide
        exact hd ⟨m, by omega⟩
      have hsub_t25 : sub5 (and5 m 25) (and5 tMask 25) = true := by
        have hsub0 := hok.2.1
        have hba : ∀ a b : Nat, ∀ j : Fin 5, bit (and5 a b) j.1 = (bit a j.1 && bit b j.1) := fun a b j => by
          have hb := sa0_bit_mk5 (bit a 0 && bit b 0) (bit a 1 && bit b 1) (bit a 2 && bit b 2) (bit a 3 && bit b 3) (bit a 4 && bit b 4)
          unfold and5; fin_cases j; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2.1; exact hb.2.2.2.2.1; exact hb.2.2.2.2.2
        unfold sub5 at hsub0 ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub0 ⊢
        have hstep : ∀ j : Fin 5, (bit m j.1 = false ∨ bit tMask j.1 = true) →
            (bit (and5 m 25) j.1 = false ∨ bit (and5 tMask 25) j.1 = true) := fun j hj => by
          rw [hba m 25 j, hba tMask 25 j]
          cases h25 : bit 25 j.1; left; simp; rcases hj with h | h; left; simp [h]; right; simp [h]
        exact ⟨⟨⟨⟨hstep 0 hsub0.1.1.1.1, hstep 1 hsub0.1.1.1.2⟩, hstep 2 hsub0.1.1.2⟩, hstep 3 hsub0.1.2⟩, hstep 4 hsub0.2⟩
      have hle31 : and5 m 25 ≤ 31 := by
        have hd : ∀ x : Fin 32, and5 x.1 25 ≤ 31 := by decide
        exact hd ⟨m, by omega⟩
      rw [← hok.2.2.2.2]
      exact maxIndepW_ge hle31 hsub_t25 (disj10_mono_mask hsub25 hok.2.2.1)
    · exact hsum_sub {ws 1, ws 2} 6 (fun w hw => by rcases (show w = ws 1 ∨ w = ws 2 by simpa using hw) with rfl | rfl; exact ⟨1, rfl, by decide⟩; exact ⟨2, rfl, by decide⟩)
    · exact hsum_sub {ws 0, ws 3, ws 4} 25 (fun w hw => by rcases (show w = ws 0 ∨ w = ws 3 ∨ w = ws 4 by simpa using hw) with rfl | rfl | rfl; exact ⟨0, rfl, by decide⟩; exact ⟨3, rfl, by decide⟩; exact ⟨4, rfl, by decide⟩)
    · exact hsum_sub {ws 3, ws 4} 24 (fun w hw => by rcases (show w = ws 3 ∨ w = ws 4 by simpa using hw) with rfl | rfl; exact ⟨3, rfl, by decide⟩; exact ⟨4, rfl, by decide⟩)
  have hi0_alpha0 : ∀ T ∈ cblk c (is 0), (T.1 ∩ W).card ≤ maxIndepW (diff5 tMask 1) badE := fun T hT => by
    have hok := hT_sub_tMask T (is 0) hi0_F4 (mem_filter.mp hT).2
    set m := b2n (decide (ws 0 ∈ T.1)) + b2n (decide (ws 1 ∈ T.1)) * 2 + b2n (decide (ws 2 ∈ T.1)) * 4 +
             b2n (decide (ws 3 ∈ T.1)) * 8 + b2n (decide (ws 4 ∈ T.1)) * 16
    have hw0_not : ws 0 ∉ T.1 := fun hw0 =>
      disjoint_left.mp ((hA.1 _ hA0).2 T (mem_filter.mp hT).2) hw0 (by simp)
    have hbit0 : bit m 0 = false := by
      rw [(sa0_bit_mk5 _ _ _ _ _).2.1, decide_eq_false hw0_not]
    have hsub_d : sub5 m (diff5 tMask 1) = true := by
      have hsub0 := hok.2.1
      have hbd : ∀ a b : Nat, ∀ j : Fin 5, bit (diff5 a b) j.1 = (bit a j.1 && !bit b j.1) := fun a b j => by
        have hb := sa0_bit_mk5 (bit a 0 && !bit b 0) (bit a 1 && !bit b 1) (bit a 2 && !bit b 2) (bit a 3 && !bit b 3) (bit a 4 && !bit b 4)
        unfold diff5; fin_cases j; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2.1; exact hb.2.2.2.2.1; exact hb.2.2.2.2.2
      unfold sub5 at hsub0 ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub0 ⊢
      have hstep : ∀ j : Fin 5, j ≠ 0 → (bit m j.1 = false ∨ bit tMask j.1 = true) →
          (bit m j.1 = false ∨ bit (diff5 tMask 1) j.1 = true) := fun j hj h => by
        rw [hbd tMask 1 j]
        have hb1 : bit 1 j.1 = false := by fin_cases j; exact (hj rfl).elim; decide; decide; decide; decide
        rw [hb1]; simpa only [Bool.not_false, Bool.and_true] using h
      exact ⟨⟨⟨⟨Or.inl hbit0, hstep 1 (by decide) hsub0.1.1.1.2⟩, hstep 2 (by decide) hsub0.1.1.2⟩, hstep 3 (by decide) hsub0.1.2⟩, hstep 4 (by decide) hsub0.2⟩
    rw [← hok.2.2.2.1]; exact maxIndepW_ge hok.1 hsub_d hok.2.2.1
  have hf12_T : ∀ f ∈ F4, b2n (bit badE 4) = 1 → ∀ T ∈ cblk c f, (T.1 ∩ ({ws 1, ws 2} : B)).card ≤ 1 := fun f hfF hf12 T hTcb => by
    have hb4 : bit badE 4 = true := by cases h : bit badE 4; simp [h, b2n] at hf12; rfl
    by_contra hgt
    have h2 : (T.1 ∩ ({ws 1, ws 2} : B)).card = 2 := by
      have := card_le_card (inter_subset_right : T.1 ∩ ({ws 1, ws 2} : B) ⊆ {ws 1, ws 2})
      rw [card_pair (hws_inj.ne (by decide))] at this; omega
    have heq : T.1 ∩ ({ws 1, ws 2} : B) = {ws 1, ws 2} :=
      eq_of_subset_of_card_le inter_subset_right (by rw [h2, card_pair (hws_inj.ne (by decide))])
    have h1 : ws 1 ∈ T.1 := (mem_inter.mp (heq.symm ▸ (by simp : ws 1 ∈ ({ws 1, ws 2} : B)))).1
    have h2' : ws 2 ∈ T.1 := (mem_inter.mp (heq.symm ▸ (by simp : ws 2 ∈ ({ws 1, ws 2} : B)))).1
    have hbf := hbadE_T T ((mem_filter.mp hTcb).2.symm ▸ hfF) 1 2 (by decide) h1 h2'
    exact Bool.false_ne_true (hbf.symm.trans hb4)
  have hf12_A : ∀ f ∈ F0, b2n (bit badE 4) = 1 → (({ws 1, ws 2} : B), f) ∉ A := fun f hf hf12 hmem => by
    have hb4 : bit badE 4 = true := by cases h : bit badE 4; simp [h, b2n] at hf12; rfl
    have hbf := hbadE_F0 1 2 (by decide) ⟨({ws 1, ws 2}, f), hmem, hf_not_ux f hf, rfl⟩
    exact Bool.false_ne_true (hbf.symm.trans hb4)
  have hRF4_split : ∀ g : ↑(Triples M) → Nat,
      ∑ T ∈ RF4, g T = (∑ T ∈ cblk c (is 0), g T) + (∑ T ∈ cblk c f1, g T) + (∑ T ∈ cblk c f2, g T) + (∑ T ∈ cblk c f3, g T) := fun g => by
    have hgrp := sum_group_colors (Triples M).attach F4 c g
    rw [← hgrp, hsum4]; rfl
  have hF0_12A_split :
      (A.filter fun q => q.2 ∉ used c A x ∧ q.1 = {ws 1, ws 2}).card =
      (if (({ws 1, ws 2} : B), f1) ∈ A then 1 else 0) +
      (if (({ws 1, ws 2} : B), f2) ∈ A then 1 else 0) +
      (if (({ws 1, ws 2} : B), f3) ∈ A then 1 else 0) := by
    have hsub_f : ∀ f : I, (A.filter fun q => q.2 = f ∧ q.1 = {ws 1, ws 2}).card = if (({ws 1, ws 2} : B), f) ∈ A then 1 else 0 := fun f => by
      by_cases hm : (({ws 1, ws 2} : B), f) ∈ A
      · rw [if_pos hm]; have : (A.filter fun q => q.2 = f ∧ q.1 = {ws 1, ws 2}) = {(({ws 1, ws 2} : B), f)} := by
          ext q; simp only [mem_filter, mem_singleton]; constructor
          · rintro ⟨_, h2, h1⟩; exact Prod.ext h1 h2
          · rintro rfl; exact ⟨hm, rfl, rfl⟩
        rw [this, card_singleton]
      · rw [if_neg hm]; exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun q hq ⟨h2, h1⟩ => hm ((Prod.ext h1 h2 : q = ({ws 1, ws 2}, f)) ▸ hq))
    have heq : (A.filter fun q => q.2 ∉ used c A x ∧ q.1 = {ws 1, ws 2}) =
        (A.filter fun q => q.2 = f1 ∧ q.1 = {ws 1, ws 2}) ∪
        (A.filter fun q => q.2 = f2 ∧ q.1 = {ws 1, ws 2}) ∪
        (A.filter fun q => q.2 = f3 ∧ q.1 = {ws 1, ws 2}) := by
      ext q; simp only [mem_union, mem_filter]
      have hmem : q.2 ∉ used c A x ↔ q.2 = f1 ∨ q.2 = f2 ∨ q.2 = f3 := by
        have : q.2 ∈ F0 ↔ q.2 = f1 ∨ q.2 = f2 ∨ q.2 = f3 := by dsimp only [F0]; rw [hF0_eq]; simp
        simpa [F0] using this
      tauto
    have d12 : Disjoint (A.filter fun q => q.2 = f1 ∧ q.1 = {ws 1, ws 2}) (A.filter fun q => q.2 = f2 ∧ q.1 = {ws 1, ws 2}) :=
      disjoint_left.mpr fun q h1 h2 => hf12 ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
    have d123 : Disjoint ((A.filter fun q => q.2 = f1 ∧ q.1 = {ws 1, ws 2}) ∪ (A.filter fun q => q.2 = f2 ∧ q.1 = {ws 1, ws 2}))
        (A.filter fun q => q.2 = f3 ∧ q.1 = {ws 1, ws 2}) :=
      disjoint_left.mpr fun q h1 h2 => by
        rcases mem_union.mp h1 with h | h
        · exact hf13 ((mem_filter.mp h).2.1.symm.trans (mem_filter.mp h2).2.1)
        · exact hf23 ((mem_filter.mp h).2.1.symm.trans (mem_filter.mp h2).2.1)
    rw [heq, card_union_of_disjoint d123, card_union_of_disjoint d12, hsub_f f1, hsub_f f2, hsub_f f3]
  have hs8_each_le : ∀ f ∈ F0,
      (∑ T ∈ cblk c f, (T.1 ∩ S8).card.choose 2) + (if (({ws 1, ws 2} : B), f) ∈ A then 1 else 0) ≤ s8Rem := fun f hf => by
    have hle' : (∑ T ∈ RF4, (T.1 ∩ S8).card.choose 2) + (A.filter fun q => q.2 ∉ used c A x ∧ q.1 = {ws 1, ws 2}).card ≤ s8Rem := hs8_le_s8Rem
    rw [hRF4_split, hF0_12A_split] at hle'
    dsimp only [F0] at hf; rw [hF0_eq] at hf
    rcases (show f = f1 ∨ f = f2 ∨ f = f3 by simpa using hf) with rfl | rfl | rfl <;> omega
  have hrW_f_le : ∀ f ∈ F0,
      (A.filter fun q => q.2 = f ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).card ≤ rWMax2 := fun f hf =>
    (card_le_card fun q hq => by
      obtain ⟨hqA, hqc, hqW, hq12⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hqA, hqc ▸ hf_not_ux f hf, hqW, hq12⟩).trans hrW_le
  have hq_F4_W : ∀ q ∈ A, q.2 ∈ F4 → (q.1 ∩ Y).Nonempty → ∃! w, w ∈ W ∧ w ∈ q.1 := fun q hqA hqF ⟨y, hy⟩ => by
    obtain ⟨z, hzy, hqe⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp hy).1
    have hzY : z ∉ Y := fun hzY => hnoAY q hqA hqF (by rw [hqe]; intro u hu; rcases (show u = y ∨ u = z by simpa using hu) with rfl | rfl; exact (mem_inter.mp hy).2; exact hzY)
    have hzx : z ≠ x := fun h => hno_xY y (mem_inter.mp hy).2 q hqA ⟨h ▸ hqe ▸ by simp, (mem_inter.mp hy).1⟩
    have hzW : z ∈ W := by
      have hm : z ∈ insert x Y ∪ W := hun_V ▸ mem_univ z
      rcases mem_union.mp hm with h1' | hW'
      · rcases mem_insert.mp h1' with rfl | hY'; exact (hzx rfl).elim; exact (hzY hY').elim
      · exact hW'
    refine ⟨z, ⟨hzW, hqe ▸ by simp⟩, fun u ⟨huW, huq⟩ => ?_⟩
    rcases (show u = y ∨ u = z by simpa [hqe] using huq) with rfl | rfl
    · exact (disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 huW).elim
    · rfl
  have hsum_p : ∀ (S0 : B), S0 ⊆ W →
      (A.filter fun q => q.2 = is 0 ∧ (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
      (A.filter fun q => q.2 = f1 ∧ (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
      (A.filter fun q => q.2 = f2 ∧ (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
      (A.filter fun q => q.2 = f3 ∧ (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty).card =
      ∑ w ∈ S0, (A.filter fun q => q.2 ∈ F4 ∧ w ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card := fun S0 hS0W => by
    let Q := A.filter fun q => q.2 ∈ F4 ∧ (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty
    have hgrp := sum_group_colors (A.filter fun q => (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty) F4 Prod.snd (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at hgrp
    have hlhs : (A.filter fun q => (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty).filter (fun q => q.2 ∈ F4) = Q := by
      ext q; simp only [Q, mem_filter]; exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, d, b, c⟩, fun ⟨a, d, b, c⟩ => ⟨⟨a, b, c⟩, d⟩⟩
    have hcol : ∀ j : I, ((A.filter fun q => (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty).filter fun q => q.2 = j) =
        (A.filter fun q => q.2 = j ∧ (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty) := fun j => by
      ext q; simp only [mem_filter]; exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, d, b, c⟩, fun ⟨a, d, b, c⟩ => ⟨⟨a, b, c⟩, d⟩⟩
    rw [hlhs, sum_congr rfl fun j _ => by rw [hcol j]] at hgrp
    rw [hsum4] at hgrp
    have hQ_S0 : ∀ q ∈ Q, (q.1 ∩ S0).card = 1 := fun q hq => by
      obtain ⟨hqA, hqF, ⟨w, hw⟩, hqY⟩ := mem_filter.mp hq
      obtain ⟨w0, ⟨_, _⟩, huniq⟩ := hq_F4_W q hqA hqF hqY
      have heq : q.1 ∩ S0 = {w} := by
        ext u; simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨huq, huS⟩
          exact (huniq u ⟨hS0W huS, huq⟩).trans (huniq w ⟨hS0W (mem_inter.mp hw).2, (mem_inter.mp hw).1⟩).symm
        · rintro rfl; exact mem_inter.mp hw
      rw [heq, card_singleton]
    have hQ_eq : Q.card = ∑ w ∈ S0, (A.filter fun q => q.2 ∈ F4 ∧ w ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card := by
      calc Q.card = ∑ q ∈ Q, (q.1 ∩ S0).card := by rw [sum_congr rfl hQ_S0, sum_const, smul_eq_mul, mul_one]
        _ = ∑ w ∈ S0, (Q.filter fun q => w ∈ q.1).card := sum_inter_incidence Q Prod.fst S0
        _ = ∑ w ∈ S0, (A.filter fun q => q.2 ∈ F4 ∧ w ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card := sum_congr rfl fun w hw => by
              congr 1; ext q; simp only [Q, mem_filter]
              exact ⟨fun ⟨⟨a, b, _, d⟩, e⟩ => ⟨a, b, e, d⟩, fun ⟨a, b, e, d⟩ => ⟨⟨a, b, ⟨w, mem_inter.mpr ⟨e, hw⟩⟩, d⟩, e⟩⟩
    rw [← hQ_eq, ← hgrp]
  have hcol_at_w : ∀ (col : I) (k : Fin 5), col ∈ F4 →
      (A.filter fun q => q.2 = col ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤
      b2n (0 < match k.1 with | 0 => pz0 | 1 => pz1 | 2 => pz2 | 3 => pz3 | _ => pz4) := fun col k hcolF => by
    by_cases he : (A.filter fun q => q.2 = col ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = 0
    · rw [he]; exact Nat.zero_le _
    · obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
      have hle1 : (A.filter fun q' => q'.2 = col ∧ ws k ∈ q'.1 ∧ (q'.1 ∩ Y).Nonempty).card ≤ 1 := by
        have hsub : (A.filter fun q' => q'.2 = col ∧ ws k ∈ q'.1 ∧ (q'.1 ∩ Y).Nonempty) ⊆ {q} := fun q' hq' => by
          rw [mem_singleton]; by_contra hne
          exact disjoint_left.mp ((hA.2 q' (mem_filter.mp hq').1 q (mem_filter.mp hq).1 hne).2
            ((mem_filter.mp hq').2.1.trans (mem_filter.mp hq).2.1.symm)) (mem_filter.mp hq').2.2.1 (mem_filter.mp hq).2.2.1
        exact (card_le_card hsub).trans (by simp)
      have hpos_k : 0 < match k.1 with | 0 => pz0 | 1 => pz1 | 2 => pz2 | 3 => pz3 | _ => pz4 := by
        rw [← hpz k]; exact card_pos.mpr ⟨q, mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1 ▸ hcolF, (mem_filter.mp hq).2.2⟩⟩
      simp only [b2n, decide_eq_true hpos_k, ↓reduceIte]; exact hle1
  have hi0_at_12 : ∀ k : Fin 5, k = 1 ∨ k = 2 →
      (A.filter fun q => q.2 = is 0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤
      b2n (0 < (if k = 1 then pz1 else pz2) && 3 ≤ (if k = 1 then pz1 else pz2) - 1 + (if k = 1 then tdF1 else tdF2) + rWMax2) := fun k hk12 => by
    by_cases he : (A.filter fun q => q.2 = is 0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = 0
    · rw [he]; exact Nat.zero_le _
    · obtain ⟨q0, hq0⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
      have hle1 : (A.filter fun q' => q'.2 = is 0 ∧ ws k ∈ q'.1 ∧ (q'.1 ∩ Y).Nonempty).card ≤ 1 := by
        have hsub : (A.filter fun q' => q'.2 = is 0 ∧ ws k ∈ q'.1 ∧ (q'.1 ∩ Y).Nonempty) ⊆ {q0} := fun q' hq' => by
          rw [mem_singleton]; by_contra hne
          exact disjoint_left.mp ((hA.2 q' (mem_filter.mp hq').1 q0 (mem_filter.mp hq0).1 hne).2
            ((mem_filter.mp hq').2.1.trans (mem_filter.mp hq0).2.1.symm)) (mem_filter.mp hq').2.2.1 (mem_filter.mp hq0).2.2.1
        exact (card_le_card hsub).trans (by simp)
      have hpos_k : 0 < (if k = 1 then pz1 else pz2) := by
        rcases hk12 with rfl | rfl
        · rw [if_pos rfl]
          have hp1 : (A.filter fun q => q.2 ∈ F4 ∧ ws 1 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = pz1 := hpz 1
          rw [← hp1]
          exact card_pos.mpr ⟨q0, mem_filter.mpr ⟨(mem_filter.mp hq0).1, (mem_filter.mp hq0).2.1 ▸ hi0_F4, (mem_filter.mp hq0).2.2⟩⟩
        · rw [if_neg (by decide)]
          have hp2 : (A.filter fun q => q.2 ∈ F4 ∧ ws 2 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = pz2 := hpz 2
          rw [← hp2]
          exact card_pos.mpr ⟨q0, mem_filter.mpr ⟨(mem_filter.mp hq0).1, (mem_filter.mp hq0).2.1 ▸ hi0_F4, (mem_filter.mp hq0).2.2⟩⟩
      let S_T := ((Triples M).attach.filter fun T => c T ∈ F4 ∧ ws k ∈ T.1).image c
      let S_Y := ((A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).erase q0).image Prod.snd
      let S_W := (A.filter fun q => q.2 ∉ used c A x ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).image Prod.snd
      have hF0_sub : F0 ⊆ S_T ∪ S_Y ∪ S_W := fun f hf => by
        have hfk : f ∈ used c A (ws k) := by
          rcases hk12 with rfl | rfl
          · exact (hF0_12 f (hf_not_ux f hf)).1
          · exact (hF0_12 f (hf_not_ux f hf)).2
        have hfF4 : f ∈ F4 := by rw [hF4_eq]; dsimp only [F0] at hf; rw [hF0_eq] at hf; rcases (show f = f1 ∨ f = f2 ∨ f = f3 by simpa using hf) with rfl | rfl | rfl <;> simp
        rcases mem_union.mp hfk with ht | hp
        · obtain ⟨T, hkT, hTc⟩ := mem_tc.mp ht
          exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTc ▸ hfF4, hkT⟩, hTc⟩))
        · obtain ⟨q, hqA, hkq, hqc⟩ := mem_pc.mp hp
          obtain ⟨z, hzk, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hkq
          have hzx : z ≠ x := fun h => hf_not_ux f hf (mem_union_right _ (mem_pc.mpr ⟨q, hqA, h ▸ hqe ▸ by simp, hqc⟩))
          have hzm : z ∈ insert x Y ∪ W := hun_V ▸ mem_univ z
          rcases mem_union.mp hzm with h1' | hzW
          · have hzY : z ∈ Y := (mem_insert.mp h1').resolve_left hzx
            have hqne : q ≠ q0 := fun h => hf_not_ux f hf (hqc.symm.trans ((congrArg Prod.snd h).trans (mem_filter.mp hq0).2.1) ▸ hi0_in_ux)
            exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨q, mem_erase.mpr ⟨hqne, mem_filter.mpr ⟨hqA, hqc ▸ hfF4, hkq, ⟨z, mem_inter.mpr ⟨hqe ▸ by simp, hzY⟩⟩⟩⟩, hqc⟩))
          · have hwkW : ws k ∈ W := by rw [hWeq]; rcases hk12 with rfl | rfl <;> simp
            have hqW : q.1 ⊆ W := by rw [hqe]; intro u hu; rcases (show u = ws k ∨ u = z by simpa using hu) with rfl | rfl; exact hwkW; exact hzW
            have hq12 : (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty := ⟨ws k, mem_inter.mpr ⟨hkq, by rcases hk12 with rfl | rfl <;> simp⟩⟩
            exact mem_union_right _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨hqA, hqc ▸ hf_not_ux f hf, hqW, hq12⟩, hqc⟩)
      have hF0c : F0.card = 3 := by dsimp only [F0]; rw [hF0_eq, card_insert_of_notMem (by simp [hf12, hf13]), card_pair hf23]
      have h3le := (card_le_card hF0_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have hcT : S_T.card ≤ if k = 1 then tdF1 else tdF2 := card_image_le.trans (by have := htdF k; rcases hk12 with rfl | rfl <;> exact this)
      have hcY : S_Y.card ≤ (if k = 1 then pz1 else pz2) - 1 := card_image_le.trans (by
        have hmem : q0 ∈ A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty :=
          mem_filter.mpr ⟨(mem_filter.mp hq0).1, (mem_filter.mp hq0).2.1 ▸ hi0_F4, (mem_filter.mp hq0).2.2⟩
        rw [card_erase_of_mem hmem]; have h := hpz k; dsimp only [F4]
        rcases hk12 with rfl | rfl
        · rw [if_pos rfl]; exact Nat.sub_le_sub_right (le_of_eq h) 1
        · rw [if_neg (by decide)]; exact Nat.sub_le_sub_right (le_of_eq h) 1)
      have hcW : S_W.card ≤ rWMax2 := card_image_le.trans hrW_le
      have h3ok : 3 ≤ (if k = 1 then pz1 else pz2) - 1 + (if k = 1 then tdF1 else tdF2) + rWMax2 := by
        clear * - hF0c h3le hcT hcY hcW; omega
      have hbt : (0 < (if k = 1 then pz1 else pz2) && 3 ≤ (if k = 1 then pz1 else pz2) - 1 + (if k = 1 then tdF1 else tdF2) + rWMax2) = true := by
        simp [hpos_k, h3ok]
      rw [hbt]; simpa [b2n] using hle1
  have hsplit_S : ∀ (col : I) (S0 : B), col ∈ F4 → S0 ⊆ W →
      (A.filter fun q => q.2 = col ∧ (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty).card =
      ∑ w ∈ S0, (A.filter fun q => q.2 = col ∧ w ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card := fun col S0 hcolF hS0W => by
    let Q := A.filter fun q => q.2 = col ∧ (q.1 ∩ S0).Nonempty ∧ (q.1 ∩ Y).Nonempty
    have h1 : ∀ q ∈ Q, (q.1 ∩ S0).card = 1 := fun q hq => by
      obtain ⟨hqA, hqc, ⟨w, hw⟩, hqY⟩ := mem_filter.mp hq
      obtain ⟨_, _, huniq⟩ := hq_F4_W q hqA (hqc ▸ hcolF) hqY
      have heq : q.1 ∩ S0 = {w} := by
        ext u; simp only [mem_inter, mem_singleton]; constructor
        · rintro ⟨huq, huS⟩; exact (huniq u ⟨hS0W huS, huq⟩).trans (huniq w ⟨hS0W (mem_inter.mp hw).2, (mem_inter.mp hw).1⟩).symm
        · rintro rfl; exact mem_inter.mp hw
      rw [heq, card_singleton]
    calc Q.card = ∑ q ∈ Q, (q.1 ∩ S0).card := by rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
      _ = ∑ w ∈ S0, (Q.filter fun q => w ∈ q.1).card := sum_inter_incidence Q Prod.fst S0
      _ = ∑ w ∈ S0, (A.filter fun q => q.2 = col ∧ w ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card := sum_congr rfl fun w hw => by
            congr 1; ext q; simp only [Q, mem_filter]
            exact ⟨fun ⟨⟨a, b, _, d⟩, e⟩ => ⟨a, b, e, d⟩, fun ⟨a, b, e, d⟩ => ⟨⟨a, b, ⟨w, mem_inter.mpr ⟨e, hw⟩⟩, d⟩, e⟩⟩
  have hS12_W : ({ws 1, ws 2} : B) ⊆ W := by rw [hWeq]; intro v hv; rcases (show v = ws 1 ∨ v = ws 2 by simpa using hv) with rfl | rfl <;> simp
  have hS34_W : ({ws 3, ws 4} : B) ⊆ W := by rw [hWeq]; intro v hv; rcases (show v = ws 3 ∨ v = ws 4 by simpa using hv) with rfl | rfl <;> simp
  have hS034_W : ({ws 0, ws 3, ws 4} : B) ⊆ W := by rw [hWeq]; intro v hv; rcases (show v = ws 0 ∨ v = ws 3 ∨ v = ws 4 by simpa using hv) with rfl | rfl | rfl <;> simp
  have hp0_12 : (A.filter fun q => q.2 = is 0 ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤
      min (b2n (0 < pz1 && 3 ≤ pz1 - 1 + tdF1 + rWMax2) + b2n (0 < pz2 && 3 ≤ pz2 - 1 + tdF2 + rWMax2)) (pz1 + pz2) := by
    rw [hsplit_S (is 0) {ws 1, ws 2} hi0_F4 hS12_W, sum_pair (hws_inj.ne (by decide))]
    have h1 := hi0_at_12 1 (Or.inl rfl); have h2 := hi0_at_12 2 (Or.inr rfl)
    have h1' : (A.filter fun q => q.2 = is 0 ∧ ws 1 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤ pz1 := by
      have hp1 : (A.filter fun q => q.2 ∈ F4 ∧ ws 1 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = pz1 := hpz 1
      rw [← hp1]; exact card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1 ▸ hi0_F4, (mem_filter.mp hq).2.2⟩
    have h2' : (A.filter fun q => q.2 = is 0 ∧ ws 2 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤ pz2 := by
      have hp2 : (A.filter fun q => q.2 ∈ F4 ∧ ws 2 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = pz2 := hpz 2
      rw [← hp2]; exact card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1 ▸ hi0_F4, (mem_filter.mp hq).2.2⟩
    simp only [Fin.reduceEq, ↓reduceIte] at h1 h2
    exact le_min (Nat.add_le_add h1 h2) (Nat.add_le_add h1' h2')
  have hp0_34 : (A.filter fun q => q.2 = is 0 ∧ (q.1 ∩ ({ws 3, ws 4} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤
      min (b2n (0 < pz3) + b2n (0 < pz4)) (pz3 + pz4) := by
    rw [hsplit_S (is 0) {ws 3, ws 4} hi0_F4 hS34_W, sum_pair (hws_inj.ne (by decide))]
    have h3 := hcol_at_w (is 0) 3 hi0_F4; have h4 := hcol_at_w (is 0) 4 hi0_F4
    have h3' : (A.filter fun q => q.2 = is 0 ∧ ws 3 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤ pz3 := by
      have hp3 : (A.filter fun q => q.2 ∈ F4 ∧ ws 3 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = pz3 := hpz 3
      rw [← hp3]; exact card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1 ▸ hi0_F4, (mem_filter.mp hq).2.2⟩
    have h4' : (A.filter fun q => q.2 = is 0 ∧ ws 4 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card ≤ pz4 := by
      have hp4 : (A.filter fun q => q.2 ∈ F4 ∧ ws 4 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = pz4 := hpz 4
      rw [← hp4]; exact card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1 ▸ hi0_F4, (mem_filter.mp hq).2.2⟩
    exact le_min (Nat.add_le_add h3 h4) (Nat.add_le_add h3' h4')
  have hcol0 := subA0_col0_s8_bound hDp hL hM hc hpos hA hws_inj hYcard hWeq hdisj_YW hxY hxW hun_V
    hA0 (fun y hy => hF4_sub_Y y hy hi0_F4) (fun q hqA hqc => hnoAY q hqA (hqc ▸ hi0_F4)) hno_xY
    ((hmc _ hi0_F4).trans hmc3) (hf12_T _ hi0_F4) (fun T hT => h34_no_pair T (mem_filter.mp hT).2)
    hi0_alpha0 (hcol_wt _ hi0_F4).2.2.1 (hcol_wt _ hi0_F4).2.2.2.2
  have hcol1 := subA0_f0_s8_bound hDp hL hM hc hpos hA hws_inj hYcard hWeq hdisj_YW hxY hxW hun_V
    (hf_not_ux f1 hf1_F0) (fun y hy => hF4_sub_Y y hy hf1_F4) (hF0_12 f1 (hf_not_ux f1 hf1_F0)).1
    (hF0_12 f1 (hf_not_ux f1 hf1_F0)).2 (fun q hqA hqc => hnoAY q hqA (hqc ▸ hf1_F4)) hno_xY
    ((hmc _ hf1_F4).trans hmc3) (fun hf12 => ⟨hf12_T _ hf1_F4 hf12, hf12_A _ hf1_F0 hf12⟩)
    (by cases bit badE 4 <;> simp [b2n]) (hcol_wt _ hf1_F4).2.1 (hcol_wt _ hf1_F4).1
    (hcol_wt _ hf1_F4).2.2.1 (hcol_wt _ hf1_F4).2.2.2.1 (hrW_f_le f1 hf1_F0) (hs8_each_le f1 hf1_F0) hs8_lt50
  have hcol2 := subA0_f0_s8_bound hDp hL hM hc hpos hA hws_inj hYcard hWeq hdisj_YW hxY hxW hun_V
    (hf_not_ux f2 hf2_F0) (fun y hy => hF4_sub_Y y hy hf2_F4) (hF0_12 f2 (hf_not_ux f2 hf2_F0)).1
    (hF0_12 f2 (hf_not_ux f2 hf2_F0)).2 (fun q hqA hqc => hnoAY q hqA (hqc ▸ hf2_F4)) hno_xY
    ((hmc _ hf2_F4).trans hmc3) (fun hf12 => ⟨hf12_T _ hf2_F4 hf12, hf12_A _ hf2_F0 hf12⟩)
    (by cases bit badE 4 <;> simp [b2n]) (hcol_wt _ hf2_F4).2.1 (hcol_wt _ hf2_F4).1
    (hcol_wt _ hf2_F4).2.2.1 (hcol_wt _ hf2_F4).2.2.2.1 (hrW_f_le f2 hf2_F0) (hs8_each_le f2 hf2_F0) hs8_lt50
  have hcol3 := subA0_f0_s8_bound hDp hL hM hc hpos hA hws_inj hYcard hWeq hdisj_YW hxY hxW hun_V
    (hf_not_ux f3 hf3_F0) (fun y hy => hF4_sub_Y y hy hf3_F4) (hF0_12 f3 (hf_not_ux f3 hf3_F0)).1
    (hF0_12 f3 (hf_not_ux f3 hf3_F0)).2 (fun q hqA hqc => hnoAY q hqA (hqc ▸ hf3_F4)) hno_xY
    ((hmc _ hf3_F4).trans hmc3) (fun hf12 => ⟨hf12_T _ hf3_F4 hf12, hf12_A _ hf3_F0 hf12⟩)
    (by cases bit badE 4 <;> simp [b2n]) (hcol_wt _ hf3_F4).2.1 (hcol_wt _ hf3_F4).1
    (hcol_wt _ hf3_F4).2.2.1 (hcol_wt _ hf3_F4).2.2.2.1 (hrW_f_le f3 hf3_F0) (hs8_each_le f3 hf3_F0) hs8_lt50
  have hk0_10 := hcol0.2.1
  have hf_rng : ∀ (f : I) (hf : f ∈ F0),
      (A.filter fun q => q.2 = f ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ b2n (0 < pz1) + b2n (0 < pz2) ∧
      (A.filter fun q => q.2 = f ∧ (q.1 ∩ ({ws 0, ws 3, ws 4} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ b2n (0 < pz0) + (b2n (0 < pz3) + b2n (0 < pz4)) ∧
      1 ≤ csz c f ∧ csz c f ≤ curMc ∧
      (A.filter fun q => q.2 = f ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).card ≤ min 2 rWMax2 ∧
      (∑ T ∈ cblk c f, (T.1 ∩ ({ws 1, ws 2} : B)).card) ≤ min 2 (pop5 (and5 tMask 6)) := fun f hf => by
    have hfF4 : f ∈ F4 := by rw [hF4_eq]; dsimp only [F0] at hf; rw [hF0_eq] at hf; rcases (show f = f1 ∨ f = f2 ∨ f = f3 by simpa using hf) with rfl | rfl | rfl <;> simp
    have h12 : (A.filter fun q => q.2 = f ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ b2n (0 < pz1) + b2n (0 < pz2) := by
      rw [hsplit_S f {ws 1, ws 2} hfF4 hS12_W, sum_pair (hws_inj.ne (by decide))]
      exact Nat.add_le_add (hcol_at_w f 1 hfF4) (hcol_at_w f 2 hfF4)
    have h034 : (A.filter fun q => q.2 = f ∧ (q.1 ∩ ({ws 0, ws 3, ws 4} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ b2n (0 < pz0) + (b2n (0 < pz3) + b2n (0 < pz4)) := by
      rw [hsplit_S f {ws 0, ws 3, ws 4} hfF4 hS034_W,
          sum_insert (by simp [hws_inj.ne (by decide : (0 : Fin 5) ≠ 3), hws_inj.ne (by decide : (0 : Fin 5) ≠ 4)]),
          sum_pair (hws_inj.ne (by decide))]
      exact Nat.add_le_add (hcol_at_w f 0 hfF4) (Nat.add_le_add (hcol_at_w f 3 hfF4) (hcol_at_w f 4 hfF4))
    have hrW2 : (A.filter fun q => q.2 = f ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).card ≤ 2 := by
      dsimp only [F0] at hf; rw [hF0_eq] at hf; rcases (show f = f1 ∨ f = f2 ∨ f = f3 by simpa using hf) with rfl | rfl | rfl
      · exact hcol1.2.1
      · exact hcol2.2.1
      · exact hcol3.2.1
    have hrem2 : (∑ T ∈ cblk c f, (T.1 ∩ ({ws 1, ws 2} : B)).card) ≤ 2 := by
      dsimp only [F0] at hf; rw [hF0_eq] at hf; rcases (show f = f1 ∨ f = f2 ∨ f = f3 by simpa using hf) with rfl | rfl | rfl
      · exact hcol1.2.2.1
      · exact hcol2.2.2.1
      · exact hcol3.2.2.1
    exact ⟨h12, h034, hpos f, hmc f hfF4, le_min hrW2 (hrW_f_le f hf), le_min hrem2 (hcol_wt f hfF4).2.2.1⟩
  have hsum_p12 : (A.filter fun q => q.2 = is 0 ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
      (A.filter fun q => q.2 = f1 ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
      (A.filter fun q => q.2 = f2 ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
      (A.filter fun q => q.2 = f3 ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card = pz1 + pz2 := by
    have hp1 : (A.filter fun q => q.2 ∈ F4 ∧ ws 1 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = pz1 := hpz 1
    have hp2 : (A.filter fun q => q.2 ∈ F4 ∧ ws 2 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = pz2 := hpz 2
    rw [hsum_p {ws 1, ws 2} hS12_W, sum_pair (hws_inj.ne (by decide)), hp1, hp2]
  have hi0_no_w0 : (A.filter fun q => q.2 = is 0 ∧ ws 0 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = 0 := by
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun q hqA ⟨hqc, hw0q, ⟨y, hy⟩⟩ => ?_)
    have hqne : q ≠ (({x, ws 0} : B), is 0) := fun h => by
      have h1' : q.1 = ({x, ws 0} : B) := congrArg Prod.fst h
      have hyq : y ∈ ({x, ws 0} : B) := h1' ▸ (mem_inter.mp hy).1
      rcases (show y = x ∨ y = ws 0 by simpa using hyq) with rfl | rfl
      · exact hxY (mem_inter.mp hy).2
      · exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (by rw [hWeq]; simp)
    exact disjoint_left.mp ((hA.2 q hqA _ hA0 hqne).2 hqc) hw0q (by simp)
  have hsum_p034 : (A.filter fun q => q.2 = is 0 ∧ (q.1 ∩ ({ws 3, ws 4} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
      (A.filter fun q => q.2 = f1 ∧ (q.1 ∩ ({ws 0, ws 3, ws 4} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
      (A.filter fun q => q.2 = f2 ∧ (q.1 ∩ ({ws 0, ws 3, ws 4} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
      (A.filter fun q => q.2 = f3 ∧ (q.1 ∩ ({ws 0, ws 3, ws 4} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card = pz0 + (pz3 + pz4) := by
    have h034_not : ws 0 ∉ ({ws 3, ws 4} : B) := by
      simp [hws_inj.ne (by decide : (0 : Fin 5) ≠ 3), hws_inj.ne (by decide : (0 : Fin 5) ≠ 4)]
    have h34_ne : ws 3 ≠ ws 4 := hws_inj.ne (by decide : (3 : Fin 5) ≠ 4)
    have h0eq : (A.filter fun q => q.2 = is 0 ∧ (q.1 ∩ ({ws 3, ws 4} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card =
        (A.filter fun q => q.2 = is 0 ∧ (q.1 ∩ ({ws 0, ws 3, ws 4} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card := by
      have hL := hsplit_S (is 0) {ws 3, ws 4} hi0_F4 hS34_W
      have hR := hsplit_S (is 0) {ws 0, ws 3, ws 4} hi0_F4 hS034_W
      rw [hL, hR, sum_insert h034_not, hi0_no_w0, zero_add]
    have hp0' : (A.filter fun q => q.2 ∈ F4 ∧ ws 0 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = pz0 := hpz 0
    have hp3' : (A.filter fun q => q.2 ∈ F4 ∧ ws 3 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = pz3 := hpz 3
    have hp4' : (A.filter fun q => q.2 ∈ F4 ∧ ws 4 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card = pz4 := hpz 4
    have hS := hsum_p {ws 0, ws 3, ws 4} hS034_W
    rw [h0eq, hS, sum_insert h034_not, sum_pair h34_ne, hp0', hp3', hp4']
  have hsum_k : csz c (is 0) + csz c f1 + csz c f2 + csz c f3 ≤ curMR := by
    rw [← hsum4 (fun f => csz c f)]; exact hR_le
  have hsum_rW : (A.filter fun q => q.2 = f1 ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).card +
      (A.filter fun q => q.2 = f2 ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).card +
      (A.filter fun q => q.2 = f3 ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).card ≤ rWMax2 := by
    have hgrp := sum_group_colors (A.filter fun q => q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty) F0 Prod.snd (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at hgrp
    have hlhs : (A.filter fun q => q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).filter (fun q => q.2 ∈ F0) =
        (A.filter fun q => q.2 ∉ used c A x ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty) := by
      ext q; simp only [F0, mem_filter, mem_sdiff, mem_univ, true_and]
      exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, d, b, c⟩, fun ⟨a, d, b, c⟩ => ⟨⟨a, b, c⟩, d⟩⟩
    have hcol : ∀ j : I, ((A.filter fun q => q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).filter fun q => q.2 = j) =
        (A.filter fun q => q.2 = j ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty) := fun j => by
      ext q; simp only [mem_filter]
      exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, d, b, c⟩, fun ⟨a, d, b, c⟩ => ⟨⟨a, b, c⟩, d⟩⟩
    rw [hlhs, sum_congr rfl fun j _ => by rw [hcol j]] at hgrp
    dsimp only [F0] at hgrp
    rw [hF0_eq, sum_insert (by simp [hf12, hf13]), sum_pair hf23] at hgrp
    clear * - hgrp hrW_le; omega
  have hsum_rem12 : (∑ T ∈ cblk c f1, (T.1 ∩ ({ws 1, ws 2} : B)).card) +
      (∑ T ∈ cblk c f2, (T.1 ∩ ({ws 1, ws 2} : B)).card) +
      (∑ T ∈ cblk c f3, (T.1 ∩ ({ws 1, ws 2} : B)).card) ≤ min 6 (tdF1 + tdF2) := by
    have h6 : (∑ T ∈ cblk c f1, (T.1 ∩ ({ws 1, ws 2} : B)).card) +
        (∑ T ∈ cblk c f2, (T.1 ∩ ({ws 1, ws 2} : B)).card) +
        (∑ T ∈ cblk c f3, (T.1 ∩ ({ws 1, ws 2} : B)).card) ≤ 6 := by
      have h1 := hcol1.2.2.1; have h2 := hcol2.2.2.1; have h3 := hcol3.2.2.1; clear * - h1 h2 h3; omega
    have htd12 : (∑ T ∈ cblk c f1, (T.1 ∩ ({ws 1, ws 2} : B)).card) +
        (∑ T ∈ cblk c f2, (T.1 ∩ ({ws 1, ws 2} : B)).card) +
        (∑ T ∈ cblk c f3, (T.1 ∩ ({ws 1, ws 2} : B)).card) ≤ tdF1 + tdF2 := by
      have hle_RF4 : (∑ T ∈ cblk c f1, (T.1 ∩ ({ws 1, ws 2} : B)).card) +
          (∑ T ∈ cblk c f2, (T.1 ∩ ({ws 1, ws 2} : B)).card) +
          (∑ T ∈ cblk c f3, (T.1 ∩ ({ws 1, ws 2} : B)).card) ≤ ∑ T ∈ RF4, (T.1 ∩ ({ws 1, ws 2} : B)).card := by
        have hs := hRF4_split (fun T => (T.1 ∩ ({ws 1, ws 2} : B)).card); clear * - hs; omega
      have hinc : ∑ T ∈ RF4, (T.1 ∩ ({ws 1, ws 2} : B)).card =
          (RF4.filter fun T => ws 1 ∈ T.1).card + (RF4.filter fun T => ws 2 ∈ T.1).card := by
        have h12_ne : ws 1 ≠ ws 2 := hws_inj.ne (by decide : (1 : Fin 5) ≠ 2)
        rw [sum_inter_incidence RF4 Subtype.val {ws 1, ws 2}, sum_pair h12_ne]
      have heq1 : (RF4.filter fun T => ws 1 ∈ T.1) = (Triples M).attach.filter fun T => c T ∈ F4 ∧ ws 1 ∈ T.1 := by
        ext T; simp only [RF4, mem_filter]; exact ⟨fun ⟨⟨a, b⟩, d⟩ => ⟨a, b, d⟩, fun ⟨a, b, d⟩ => ⟨⟨a, b⟩, d⟩⟩
      have heq2 : (RF4.filter fun T => ws 2 ∈ T.1) = (Triples M).attach.filter fun T => c T ∈ F4 ∧ ws 2 ∈ T.1 := by
        ext T; simp only [RF4, mem_filter]; exact ⟨fun ⟨⟨a, b⟩, d⟩ => ⟨a, b, d⟩, fun ⟨a, b, d⟩ => ⟨⟨a, b⟩, d⟩⟩
      have h1 : (RF4.filter fun T => ws 1 ∈ T.1).card ≤ tdF1 := by rw [heq1]; exact htdF 1
      have h2 : (RF4.filter fun T => ws 2 ∈ T.1).card ≤ tdF2 := by rw [heq2]; exact htdF 2
      clear * - hle_RF4 hinc h1 h2; omega
    exact le_min h6 htd12
  have hmR4 : 4 ≤ curMR := by
    have h0 := hpos (is 0); have h1 := hpos f1; have h2 := hpos f2; have h3 := hpos f3
    clear * - h0 h1 h2 h3 hsum_k; omega
  have hsum_cY_eq : (∑ T ∈ cblk c (is 0), (T.1 ∩ Y).card.choose 2) +
      (∑ T ∈ cblk c f1, (T.1 ∩ Y).card.choose 2) +
      (∑ T ∈ cblk c f2, (T.1 ∩ Y).card.choose 2) +
      (∑ T ∈ cblk c f3, (T.1 ∩ Y).card.choose 2) =
      ∑ T ∈ RF4, (T.1 ∩ Y).card.choose 2 := (hRF4_split (fun T => (T.1 ∩ Y).card.choose 2)).symm
  have hsum_cS8_le : (∑ T ∈ cblk c (is 0), (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) +
      ((∑ T ∈ cblk c f1, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) + (if (({ws 1, ws 2} : B), f1) ∈ A then 1 else 0)) +
      ((∑ T ∈ cblk c f2, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) + (if (({ws 1, ws 2} : B), f2) ∈ A then 1 else 0)) +
      ((∑ T ∈ cblk c f3, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) + (if (({ws 1, ws 2} : B), f3) ∈ A then 1 else 0)) ≤ s8Rem := by
    have hle' := hs8_le_s8Rem
    change (∑ T ∈ RF4, (T.1 ∩ (Y ∪ {ws 1, ws 2})).card.choose 2) + _ ≤ s8Rem at hle'
    rw [hRF4_split, hF0_12A_split] at hle'
    clear * - hle'; omega
  have hk0_le_mr : csz c (is 0) ≤ curMR - 3 := by
    have h1 := hpos f1; have h2 := hpos f2; have h3 := hpos f3; clear * - h1 h2 h3 hsum_k; omega
  have hsum_cY_le : (∑ T ∈ cblk c (is 0), (T.1 ∩ Y).card.choose 2) +
      (∑ T ∈ cblk c f1, (T.1 ∩ Y).card.choose 2) +
      (∑ T ∈ cblk c f2, (T.1 ∩ Y).card.choose 2) +
      (∑ T ∈ cblk c f3, (T.1 ∩ Y).card.choose 2) ≤ yRem := hsum_cY_eq.le.trans hq4_le_yRem
  have hp0_6 : (A.filter fun q => q.2 = is 0 ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
      (A.filter fun q => q.2 = is 0 ∧ (q.1 ∩ ({ws 3, ws 4} : B)).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ 6 := by
    have hp := hpos (is 0); clear * - hk0_10 hp; omega
  change exactF4S8 pz0 pz1 pz2 pz3 pz4 tdF0 tdF1 tdF2 tdF3 tdF4 badE curMR curMc rWMax2 yRem s8Rem ≤ ∑ T ∈ RF4, (T.1 ∩ Y).card.choose 2
  rw [← hsum_cY_eq]
  exact @exactF4S8_sound pz0 pz1 pz2 pz3 pz4 tdF0 tdF1 tdF2 tdF3 tdF4 badE curMR curMc rWMax2 yRem s8Rem
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hmR4 (lt_trans hs8_lt50 (by decide)) hp0_12 hp0_34 hp0_6
    (hpos (is 0)) (le_min (hmc _ hi0_F4) hk0_le_mr) hk0_10
    hcol0.2.2 (hf_rng f1 hf1_F0) (hf_rng f2 hf2_F0) (hf_rng f3 hf3_F0)
    hcol1.2.2.2 hcol2.2.2.2 hcol3.2.2.2
    hsum_p12 hsum_p034 hsum_k hsum_rW hsum_rem12 hsum_cY_le hsum_cS8_le
lemma subA0_eOk_uEdge {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {ew : Nat} (a b : Fin 5) (hab : a ≠ b)
    (hew_ab : bit ew (edgeIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ remaining M A))
    {oa ob : EOpt} {qa qb : Nat}
    (hua_uh : (used c A (ws a)).card ≤ (EOpt.uh oa)) (hub_uh : (used c A (ws b)).card ≤ (EOpt.uh ob))
    (hqa : qa ≤ quadDegree L (ws a)) (hqb : qb ≤ quadDegree L (ws b))
    (hpta : (EOpt.pt oa) = (11 + (EOpt.r oa) + (EOpt.ma oa) - qa) / 2) (hptb : (EOpt.pt ob) = (11 + (EOpt.r ob) + (EOpt.ma ob) - qb) / 2)
    (hrma : (EOpt.rm oa) = (EOpt.r oa) + (EOpt.ma oa)) (hrmb : (EOpt.rm ob) = (EOpt.r ob) + (EOpt.ma ob))
    (hpda : pd M (ws a) ≤ (EOpt.r oa) + (EOpt.ma oa)) (hpdb : pd M (ws b) ≤ (EOpt.r ob) + (EOpt.ma ob))
    {ua ub : UOpt}
    (hua_u : (UOpt.u ua) = b2n (decide (is 1 ∈ used c A (ws a))) + b2n (decide (is 2 ∈ used c A (ws a))) * 2 + b2n (decide (is 3 ∈ used c A (ws a))) * 4)
    (hub_u : (UOpt.u ub) = b2n (decide (is 1 ∈ used c A (ws b))) + b2n (decide (is 2 ∈ used c A (ws b))) * 2 + b2n (decide (is 3 ∈ used c A (ws b))) * 4)
    (hua_u_uh : (used c A (ws a)).card ≤ (UOpt.uh ua)) (hub_u_uh : (used c A (ws b)).card ≤ (UOpt.uh ub)) :
    (!bit ew (edgeIdx a.1 b.1) || (Nat.ble 7 ((EOpt.uh oa) + (EOpt.uh ob)) && Nat.ble 14 ((EOpt.pt oa) + (EOpt.pt ob)) && Nat.ble (6 + qa + qb) ((EOpt.rm oa) + (EOpt.rm ob)))) = true ∧
    (!bit ew (edgeIdx a.1 b.1) || (or3 (UOpt.u ua) (UOpt.u ub) == 7 && Nat.ble (7 + pop3 (and3 (UOpt.u ua) (UOpt.u ub))) ((UOpt.uh ua) + (UOpt.uh ub)))) = true := by
  by_cases he : ({ws a, ws b} : B) ∈ remaining M A
  · have hbt : bit ew (edgeIdx a.1 b.1) = true := hew_ab.trans (decide_eq_true he)
    have hun := no_add hA hmin he
    have hcu := card_union_add_card_inter (used c A (ws a)) (used c A (ws b))
    rw [hun, card_univ, Fintype.card_fin] at hcu
    have hhe : ({ws a, ws b} : B) ∈ M := (mem_filter.mp (mem_sdiff.mp he).1).1
    have hep := QuadCore.endpoints hM (ws a) (ws b) (hws_inj.ne hab) hhe
    have hvba := QuadCore.vertexBudget hM (ws a); have hvbb := QuadCore.vertexBudget hM (ws b)
    simp only [← pd_eq_pairDegree] at hep hvba hvbb
    have hpt_le_a : pd M (ws a) + largeDegree L (ws a) ≤ (EOpt.pt oa) := by
      rw [hpta]; clear * - hvba hpda hqa; omega
    have hpt_le_b : pd M (ws b) + largeDegree L (ws b) ≤ (EOpt.pt ob) := by
      rw [hptb]; clear * - hvbb hpdb hqb; omega
    have heOk : (Nat.ble 7 ((EOpt.uh oa) + (EOpt.uh ob)) && Nat.ble 14 ((EOpt.pt oa) + (EOpt.pt ob)) && Nat.ble (6 + qa + qb) ((EOpt.rm oa) + (EOpt.rm ob))) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]
      exact ⟨⟨by clear * - hcu hua_uh hub_uh; omega, by have h1 := hep.1; clear * - h1 hpt_le_a hpt_le_b; omega⟩,
        by rw [hrma, hrmb]; have h2 := hep.2; clear * - h2 hqa hqb hpda hpdb; omega⟩
    have hba := sa0_bit_mk3 (decide (is 1 ∈ used c A (ws a))) (decide (is 2 ∈ used c A (ws a))) (decide (is 3 ∈ used c A (ws a)))
    have hbb := sa0_bit_mk3 (decide (is 1 ∈ used c A (ws b))) (decide (is 2 ∈ used c A (ws b))) (decide (is 3 ∈ used c A (ws b)))
    rw [← hua_u] at hba; rw [← hub_u] at hbb
    have hor_bit : ∀ k : Fin 3, (bit (UOpt.u ua) k.1 || bit (UOpt.u ub) k.1) = true := fun k => by
      have hm : is ⟨k.1 + 1, by omega⟩ ∈ used c A (ws a) ∪ used c A (ws b) := hun.symm ▸ mem_univ _
      rcases mem_union.mp hm with h1 | h2
      · fin_cases k
        · change (bit (UOpt.u ua) 0 || bit (UOpt.u ub) 0) = true; change is 1 ∈ used c A (ws a) at h1; rw [hba.2.1, decide_eq_true h1]; rfl
        · change (bit (UOpt.u ua) 1 || bit (UOpt.u ub) 1) = true; change is 2 ∈ used c A (ws a) at h1; rw [hba.2.2.1, decide_eq_true h1]; rfl
        · change (bit (UOpt.u ua) 2 || bit (UOpt.u ub) 2) = true; change is 3 ∈ used c A (ws a) at h1; rw [hba.2.2.2, decide_eq_true h1]; rfl
      · fin_cases k
        · change (bit (UOpt.u ua) 0 || bit (UOpt.u ub) 0) = true; change is 1 ∈ used c A (ws b) at h2; rw [hbb.2.1, decide_eq_true h2]; simp
        · change (bit (UOpt.u ua) 1 || bit (UOpt.u ub) 1) = true; change is 2 ∈ used c A (ws b) at h2; rw [hbb.2.2.1, decide_eq_true h2]; simp
        · change (bit (UOpt.u ua) 2 || bit (UOpt.u ub) 2) = true; change is 3 ∈ used c A (ws b) at h2; rw [hbb.2.2.2, decide_eq_true h2]; simp
    have hor7 : or3 (UOpt.u ua) (UOpt.u ub) = 7 := by
      have h0 : (bit (UOpt.u ua) 0 || bit (UOpt.u ub) 0) = true := hor_bit 0
      have h1 : (bit (UOpt.u ua) 1 || bit (UOpt.u ub) 1) = true := hor_bit 1
      have h2 : (bit (UOpt.u ua) 2 || bit (UOpt.u ub) 2) = true := hor_bit 2
      unfold or3; rw [h0, h1, h2]; rfl
    have hand_le : pop3 (and3 (UOpt.u ua) (UOpt.u ub)) ≤ (used c A (ws a) ∩ used c A (ws b)).card := by
      have hp3 : ∀ x : Fin 8, pop3 x.1 = b2n (bit x.1 0) + b2n (bit x.1 1) + b2n (bit x.1 2) := by decide
      have ha3 := sa0_bit_mk3 (bit (UOpt.u ua) 0 && bit (UOpt.u ub) 0) (bit (UOpt.u ua) 1 && bit (UOpt.u ub) 1) (bit (UOpt.u ua) 2 && bit (UOpt.u ub) 2)
      have heq_a : and3 (UOpt.u ua) (UOpt.u ub) = b2n (bit (UOpt.u ua) 0 && bit (UOpt.u ub) 0) + b2n (bit (UOpt.u ua) 1 && bit (UOpt.u ub) 1) * 2 + b2n (bit (UOpt.u ua) 2 && bit (UOpt.u ub) 2) * 4 := rfl
      have hlt_a : and3 (UOpt.u ua) (UOpt.u ub) < 8 := heq_a ▸ ha3.1
      have hp3' := hp3 ⟨and3 (UOpt.u ua) (UOpt.u ub), hlt_a⟩; dsimp only at hp3'
      rw [hp3', heq_a, ha3.2.1, ha3.2.2.1, ha3.2.2.2,
          hba.2.1, hba.2.2.1, hba.2.2.2, hbb.2.1, hbb.2.2.1, hbb.2.2.2]
      let U3 : Finset I := {is 1, is 2, is 3}
      have hc := card_le_card (inter_subset_left : (used c A (ws a) ∩ used c A (ws b)) ∩ U3 ⊆ used c A (ws a) ∩ used c A (ws b))
      have hsum : ((used c A (ws a) ∩ used c A (ws b)) ∩ U3).card =
          ∑ j ∈ U3, if j ∈ used c A (ws a) ∧ j ∈ used c A (ws b) then 1 else 0 := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext j
        simp only [mem_inter, mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [hsum, sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
          sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))] at hc
      have ht : ∀ (P Q : Prop) [Decidable P] [Decidable Q], b2n (decide P && decide Q) = if P ∧ Q then 1 else 0 := fun P Q _ _ => by
        by_cases h1 : P <;> by_cases h2 : Q <;> simp [b2n, h1, h2]
      rw [ht, ht, ht]; clear * - hc; omega
    have huEdge : (or3 (UOpt.u ua) (UOpt.u ub) == 7 && Nat.ble (7 + pop3 (and3 (UOpt.u ua) (UOpt.u ub))) ((UOpt.uh ua) + (UOpt.uh ub))) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
      exact ⟨hor7, by clear * - hcu hand_le hua_u_uh hub_u_uh; omega⟩
    rw [hbt]; simp [heOk, huEdge]
  · have hbf : bit ew (edgeIdx a.1 b.1) = false := hew_ab.trans (decide_eq_false he)
    rw [hbf]; simp
lemma subA0_pt34_ge5 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {x : V} {ws : Fin 5 → V}
    {T0 : ↑(Triples M)} (hT0 : T0.1 = {x, ws 3, ws 4})
    (hpdx : pd M x = 9)
    {o3 o4 : EOpt} {q3 q4 : Nat}
    (hq3 : q3 ≤ quadDegree L (ws 3)) (hq4 : q4 ≤ quadDegree L (ws 4))
    (hpt3 : (EOpt.pt o3) = (11 + (EOpt.r o3) + (EOpt.ma o3) - q3) / 2) (hpt4 : (EOpt.pt o4) = (11 + (EOpt.r o4) + (EOpt.ma o4) - q4) / 2)
    (hpd3 : pd M (ws 3) ≤ (EOpt.r o3) + (EOpt.ma o3)) (hpd4 : pd M (ws 4) ≤ (EOpt.r o4) + (EOpt.ma o4)) :
    5 ≤ (EOpt.pt o3) + (EOpt.pt o4) := by
  have hT0M : T0.1 ∈ M := (mem_filter.mp T0.2).1
  have hconf := QuadCore.conflict hM T0.1 hT0M
  let sx := (M.erase T0.1).filter fun b => x ∈ b
  let s3 := (M.erase T0.1).filter fun b => ws 3 ∈ b
  let s4 := (M.erase T0.1).filter fun b => ws 4 ∈ b
  have hsub : (M.erase T0.1).filter (fun a => (T0.1 ∩ a).Nonempty) ⊆ sx ∪ s3 ∪ s4 := fun b hb => by
    obtain ⟨hbM, ⟨v, hv⟩⟩ := mem_filter.mp hb
    have hvT : v ∈ ({x, ws 3, ws 4} : B) := hT0 ▸ (mem_inter.mp hv).1
    rcases (show v = x ∨ v = ws 3 ∨ v = ws 4 by simpa using hvT) with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hbM, (mem_inter.mp hv).2⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hbM, (mem_inter.mp hv).2⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hbM, (mem_inter.mp hv).2⟩)
  have hle_u := hconf.trans ((card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
  have hdeg_le : ∀ v ∈ T0.1, ((M.erase T0.1).filter fun b => v ∈ b).card + 1 ≤ pd M v + largeDegree L v := fun v hv => by
    have h1 : (M.filter fun b => v ∈ b).card = ((M.erase T0.1).filter fun b => v ∈ b).card + 1 := by
      have heq : M.filter (fun b => v ∈ b) = insert T0.1 ((M.erase T0.1).filter fun b => v ∈ b) := by
        ext b; simp only [mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨hbM, hvb⟩; by_cases h : b = T0.1; exact Or.inl h; exact Or.inr ⟨⟨h, hbM⟩, hvb⟩
        · rintro (rfl | ⟨⟨_, hbM⟩, hvb⟩); exact ⟨hT0M, hv⟩; exact ⟨hbM, hvb⟩
      rw [heq, card_insert_of_notMem (by simp)]
    have hsub' : M.filter (fun b => v ∈ b) ⊆ (Pairs M).filter (fun b => v ∈ b) ∪ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b) := fun b hb => by
      obtain ⟨hbM, hvb⟩ := mem_filter.mp hb
      have hbL : b ∈ L := QuadCore.subset hM hbM
      have h2 := QuadFrame.minSize hL b hbL
      by_cases h2e : b.card = 2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hbM, h2e⟩, hvb⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hbL, by clear * - h2 h2e; omega, hvb⟩)
    have hcu := (card_le_card hsub').trans (card_union_le _ _)
    have hld : (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = largeDegree L v := by
      rfl
    have hpdv : ((Pairs M).filter fun b => v ∈ b).card = pd M v := rfl
    rw [hpdv, hld] at hcu; clear * - h1 hcu; omega
  have hdx := hdeg_le x (by rw [hT0]; simp)
  have hd3 := hdeg_le (ws 3) (by rw [hT0]; simp)
  have hd4 := hdeg_le (ws 4) (by rw [hT0]; simp)
  have hvbx := QuadCore.vertexBudget hM x
  have hvb3 := QuadCore.vertexBudget hM (ws 3)
  have hvb4 := QuadCore.vertexBudget hM (ws 4)
  rw [← pd_eq_pairDegree] at hvbx hvb3 hvb4
  have hlx : largeDegree L x ≤ 1 := by clear * - hvbx hpdx; omega
  have hpt_le_3 : pd M (ws 3) + largeDegree L (ws 3) ≤ (EOpt.pt o3) := by rw [hpt3]; clear * - hvb3 hpd3 hq3; omega
  have hpt_le_4 : pd M (ws 4) + largeDegree L (ws 4) ≤ (EOpt.pt o4) := by rw [hpt4]; clear * - hvb4 hpd4 hq4; omega
  dsimp only [sx, s3, s4] at hle_u
  clear * - hle_u hdx hd3 hd4 hpdx hlx hpt_le_3 hpt_le_4; omega
lemma subA0_mfEff_34 {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} {ws : Fin 5 → V} {is : Fin 4 → I} (his_inj : Function.Injective is)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    {f0 : I} (hf0x : f0 ∉ used c A x) (hf0w0 : f0 ∉ used c A (ws 0))
    (hF0_12 : ∀ f : I, f ∉ used c A x → f ∈ used c A (ws 1) ∧ f ∈ used c A (ws 2))
    {ew : Nat} (hew_bit : ∀ a b : Fin 5, a ≠ b → bit ew (edgeIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ remaining M A))
    {u1 u2 : UOpt}
    (hu1_pop : pop3 (UOpt.u u1) = (used c A (ws 1) ∩ ({is 1, is 2, is 3} : Finset I)).card)
    (hu2_pop : pop3 (UOpt.u u2) = (used c A (ws 2) ∩ ({is 1, is 2, is 3} : Finset I)).card)
    (hu1_uh : (used c A (ws 1)).card ≤ (UOpt.uh u1))
    (hu2_uh : (used c A (ws 2)).card ≤ (UOpt.uh u2))
    (k : Fin 5) (hk : k = 3 ∨ k = 4) :
    let no0_1 := (UOpt.uh u1) == pop3 (UOpt.u u1) + 3
    let no0_2 := (UOpt.uh u2) == pop3 (UOpt.u u2) + 3
    let e0 := if k = 3 then 2 else 3
    let e1 := if k = 3 then 5 else 6
    let e2 := if k = 3 then 7 else 8
    b2n (bit ew e0) + b2n ((no0_1 && bit ew e1) || (no0_2 && bit ew e2)) ≤
      (used c A (ws k) ∩ a1a0_F4 M c A x p0).card := by
  intro no0_1 no0_2 e0 e1 e2
  have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
  let F4 := a1a0_F4 M c A x p0
  let U3 : Finset I := {is 1, is 2, is 3}
  have hf0_F4 : f0 ∈ F4 := by
    dsimp only [F4, a1a0_F4]; rw [hp0_eq]; exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hf0x⟩)
  have hi0_F4 : is 0 ∈ F4 := by dsimp only [F4, a1a0_F4]; rw [hp0_eq]; simp
  have hf0_ne0 : f0 ≠ is 0 := fun h => hf0x (by rw [h, hux]; simp)
  have hpart_used : ∀ v : V, (used c A v).card = (used c A v ∩ U3).card + (used c A v ∩ F4).card := fun v => by
    have hd : Disjoint (used c A v ∩ U3) (used c A v ∩ F4) :=
      disjoint_left.mpr fun j h1 h2 => disjoint_left.mp hFU.1 (mem_inter.mp h2).2 (mem_inter.mp h1).2
    have hu : (used c A v ∩ U3) ∪ (used c A v ∩ F4) = used c A v := by
      ext j; simp only [mem_union, mem_inter]
      exact ⟨fun h => h.elim And.left And.left, fun hj => by
        have hm : j ∈ F4 ∪ U3 := by rw [hFU.2.1]; exact mem_univ j
        rcases mem_union.mp hm with h1 | h2; exact Or.inr ⟨hj, h1⟩; exact Or.inl ⟨hj, h2⟩⟩
    calc (used c A v).card = ((used c A v ∩ U3) ∪ (used c A v ∩ F4)).card := by rw [hu]
      _ = (used c A v ∩ U3).card + (used c A v ∩ F4).card := card_union_of_disjoint hd
  have hF4_card : F4.card = 4 := by
    have hU3c : U3.card = 3 := by
      dsimp only [U3]; rw [card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
        card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
    have hu := card_union_of_disjoint hFU.1; rw [hFU.2.1, card_univ, Fintype.card_fin, hU3c] at hu
    dsimp only [F4]; clear * - hu; omega
  have hno0_of : ∀ (j : Fin 5) (uj : UOpt), (j = 1 ∨ j = 2) →
      pop3 (UOpt.u uj) = (used c A (ws j) ∩ U3).card → (used c A (ws j)).card ≤ (UOpt.uh uj) →
      (UOpt.uh uj) = pop3 (UOpt.u uj) + 3 → is 0 ∉ used c A (ws j) := fun j uj hj12 hpop huh heq hi0j => by
    have hF0_sub : (univ : Finset I) \ used c A x ⊆ used c A (ws j) ∩ F4 := fun f hf => by
      have hfnot := (mem_sdiff.mp hf).2
      have hfj : f ∈ used c A (ws j) := by rcases hj12 with rfl | rfl; exact (hF0_12 f hfnot).1; exact (hF0_12 f hfnot).2
      exact mem_inter.mpr ⟨hfj, by dsimp only [F4, a1a0_F4]; rw [hp0_eq]; exact mem_insert_of_mem hf⟩
    have hF4_sub : F4 ⊆ used c A (ws j) ∩ F4 := fun f hf => by
      have hFeq : F4 = insert (is 0) ((univ : Finset I) \ used c A x) := by dsimp only [F4, a1a0_F4]; rw [hp0_eq]
      rw [hFeq] at hf; rcases mem_insert.mp hf with rfl | hf0
      · exact mem_inter.mpr ⟨hi0j, hi0_F4⟩
      · exact hF0_sub hf0
    have hc4 : 4 ≤ (used c A (ws j) ∩ F4).card := hF4_card ▸ card_le_card hF4_sub
    have hp := hpart_used (ws j)
    clear * - hp hpop huh heq hc4; omega
  have h1 : bit ew e0 = true → f0 ∈ used c A (ws k) ∩ F4 := fun hb => by
    have heq : edgeIdx 0 k.1 = e0 := by rcases hk with rfl | rfl <;> rfl
    have hne : (0 : Fin 5) ≠ k := by rcases hk with rfl | rfl <;> decide
    have hrem : ({ws 0, ws k} : B) ∈ remaining M A := of_decide_eq_true ((hew_bit 0 k hne).symm.trans (heq.symm ▸ hb))
    exact mem_inter.mpr ⟨(mem_union.mp (no_add hA hmin hrem ▸ mem_univ f0)).resolve_left hf0w0, hf0_F4⟩
  have h2 : ((no0_1 && bit ew e1) || (no0_2 && bit ew e2)) = true → is 0 ∈ used c A (ws k) ∩ F4 := fun hb => by
    rcases Bool.or_eq_true_iff.mp hb with h1' | h2'
    · obtain ⟨hn1, hb1⟩ := Bool.and_eq_true_iff.mp h1'
      have hnot0 := hno0_of 1 u1 (Or.inl rfl) hu1_pop hu1_uh (beq_iff_eq.mp hn1)
      have heq : edgeIdx 1 k.1 = e1 := by rcases hk with rfl | rfl <;> rfl
      have hne : (1 : Fin 5) ≠ k := by rcases hk with rfl | rfl <;> decide
      have hrem : ({ws 1, ws k} : B) ∈ remaining M A := of_decide_eq_true ((hew_bit 1 k hne).symm.trans (heq.symm ▸ hb1))
      exact mem_inter.mpr ⟨(mem_union.mp (no_add hA hmin hrem ▸ mem_univ (is 0))).resolve_left hnot0, hi0_F4⟩
    · obtain ⟨hn2, hb2⟩ := Bool.and_eq_true_iff.mp h2'
      have hnot0 := hno0_of 2 u2 (Or.inr rfl) hu2_pop hu2_uh (beq_iff_eq.mp hn2)
      have heq : edgeIdx 2 k.1 = e2 := by rcases hk with rfl | rfl <;> rfl
      have hne : (2 : Fin 5) ≠ k := by rcases hk with rfl | rfl <;> decide
      have hrem : ({ws 2, ws k} : B) ∈ remaining M A := of_decide_eq_true ((hew_bit 2 k hne).symm.trans (heq.symm ▸ hb2))
      exact mem_inter.mpr ⟨(mem_union.mp (no_add hA hmin hrem ▸ mem_univ (is 0))).resolve_left hnot0, hi0_F4⟩
  cases hb1 : bit ew e0 <;> cases hb2 : ((no0_1 && bit ew e1) || (no0_2 && bit ew e2))
  · simp [b2n]
  · simp only [b2n, Bool.false_eq_true, ↓reduceIte, zero_add]; exact Finset.one_le_card.mpr ⟨is 0, h2 hb2⟩
  · simp only [b2n, Bool.false_eq_true, ↓reduceIte, add_zero]; exact Finset.one_le_card.mpr ⟨f0, h1 hb1⟩
  · simp only [b2n, ↓reduceIte]
    have hsub : ({f0, is 0} : Finset I) ⊆ used c A (ws k) ∩ F4 := insert_subset (h1 hb1) (singleton_subset_iff.mpr (h2 hb2))
    have hc := card_le_card hsub; rw [card_pair hf0_ne0] at hc; exact hc
lemma subA0_pop1_U3 {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hYeq : Y = nb (remaining M A) x) (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    (hF4_sub_Y : ∀ y ∈ Y, a1a0_F4 M c A x p0 ⊆ used c A y)
    (hnoAY : ∀ q ∈ A, q.2 ∈ a1a0_F4 M c A x p0 → ¬ q.1 ⊆ Y)
    (hno_xY : ∀ y ∈ Y, ∀ q ∈ A, ¬ (x ∈ q.1 ∧ y ∈ q.1))
    {pz0 pz1 pz2 pz3 pz4 : Nat}
    (hpz : ∀ k : Fin 5,
      (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card =
        match k.1 with | 0 => pz0 | 1 => pz1 | 2 => pz2 | 3 => pz3 | _ => pz4)
    (k : Fin 5) {uV nwV pV : Nat}
    (huV : uV = b2n (decide (is 1 ∈ used c A (ws k))) + b2n (decide (is 2 ∈ used c A (ws k))) * 2 + b2n (decide (is 3 ∈ used c A (ws k))) * 4)
    (hnwV : nwV ≤ (nb (remaining M A) (ws k) ∩ Y).card)
    (hpV : pV = match k.1 with | 0 => pz0 | 1 => pz1 | 2 => pz2 | 3 => pz3 | _ => pz4) :
    let mpF := b2n (Nat.blt 0 pz0) + b2n (Nat.blt 0 pz1) + b2n (Nat.blt 0 pz2) + b2n (Nat.blt 0 pz3) + b2n (Nat.blt 0 pz4)
    (if pop3 uV == 1 && Nat.blt 0 nwV then nwV * (3 - (mpF - b2n (Nat.blt 0 pV))) else 0) ≤
      ∑ y ∈ Y, (A.filter fun q => q.2 ∈ ({is 1, is 2, is 3} : Finset I) ∧ y ∈ q.1).card := by
  intro mpF
  by_cases hcond : (pop3 uV == 1 && Nat.blt 0 nwV) = true
  · rw [if_pos hcond]
    obtain ⟨hpop1, hnw_pos⟩ := Bool.and_eq_true_iff.mp hcond
    have hpop1' : pop3 uV = 1 := beq_iff_eq.mp hpop1
    have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
    let F4 := a1a0_F4 M c A x p0
    let U3 : Finset I := {is 1, is 2, is 3}
    have huU3 : (used c A (ws k) ∩ U3).card = 1 := by
      have hp3 : ∀ z : Fin 8, pop3 z.1 = b2n (bit z.1 0) + b2n (bit z.1 1) + b2n (bit z.1 2) := by decide
      have hb := sa0_bit_mk3 (decide (is 1 ∈ used c A (ws k))) (decide (is 2 ∈ used c A (ws k))) (decide (is 3 ∈ used c A (ws k)))
      rw [← huV] at hb
      have heq := hp3 ⟨uV, hb.1⟩; dsimp only at heq
      rw [hpop1', hb.2.1, hb.2.2.1, hb.2.2.2] at heq
      have hsum : (used c A (ws k) ∩ U3).card = ∑ j ∈ U3, if j ∈ used c A (ws k) then 1 else 0 := by
        rw [← sum_filter, card_eq_sum_ones]; congr 1; ext j; simp [mem_inter, mem_filter, and_comm]
      rw [hsum, sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
          sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
      have ht : ∀ (P : Prop) [Decidable P], b2n (decide P) = if P then 1 else 0 := fun P _ => by by_cases h : P <;> simp [b2n, h]
      rw [ht, ht, ht] at heq; clear * - heq; omega
    have hpt : ∀ y ∈ nb (remaining M A) (ws k) ∩ Y,
        3 - (mpF - b2n (Nat.blt 0 pV)) ≤ (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := fun y hy => by
      obtain ⟨hy_nb, hyY⟩ := mem_inter.mp hy
      have he_wy : ({ws k, y} : B) ∈ remaining M A := mem_nb.mp hy_nb
      have he_xy : ({x, y} : B) ∈ remaining M A := mem_nb.mp (hYeq ▸ hyY)
      have hwkW : ws k ∈ W := by rw [hWeq]; fin_cases k <;> simp
      have hwkx : ws k ≠ x := fun h => hxW (h ▸ hwkW)
      have hry2 : 2 ≤ rdeg M A y := by
        have hnb := nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1) y
        have hx_in : x ∈ nb (remaining M A) y := by rw [mem_nb, Finset.pair_comm]; exact he_xy
        have hw_in : ws k ∈ nb (remaining M A) y := by rw [mem_nb, Finset.pair_comm]; exact he_wy
        have hc := card_le_card (insert_subset hw_in (singleton_subset_iff.mpr hx_in))
        rw [card_pair hwkx, hnb] at hc; exact hc
      have hun := no_add hA hmin he_wy
      have hU3_miss : U3 \ used c A (ws k) ⊆ used c A y ∩ U3 := fun j hj => by
        obtain ⟨hjU3, hjnot⟩ := mem_sdiff.mp hj
        exact mem_inter.mpr ⟨(mem_union.mp (hun ▸ mem_univ j)).resolve_left hjnot, hjU3⟩
      have hU3_ge2 : 2 ≤ (used c A y ∩ U3).card := by
        have hsd := card_sdiff_add_card_inter U3 (used c A (ws k))
        have hU3c : U3.card = 3 := by
          dsimp only [U3]; rw [card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
            card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
        rw [inter_comm, huU3, hU3c] at hsd
        have := card_le_card hU3_miss; clear * - hsd this; omega
      have hF4_ge4 : 4 ≤ (used c A y ∩ F4).card := by
        have hsub : F4 ⊆ used c A y ∩ F4 := fun j hj => mem_inter.mpr ⟨hF4_sub_Y y hyY hj, hj⟩
        have hU3c : U3.card = 3 := by
          dsimp only [U3]; rw [card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
            card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
        have h4 : F4.card = 4 := by
          have hu := card_union_of_disjoint hFU.1; rw [hFU.2.1, card_univ, Fintype.card_fin, hU3c] at hu; dsimp only [F4]; clear * - hu; omega
        rw [← h4]; exact card_le_card hsub
      have huy6 : 6 ≤ (used c A y).card := by
        have hd : Disjoint (used c A y ∩ U3) (used c A y ∩ F4) :=
          disjoint_left.mpr fun j h1 h2 => disjoint_left.mp hFU.1 (mem_inter.mp h2).2 (mem_inter.mp h1).2
        have hu := card_le_card (union_subset inter_subset_left inter_subset_left : (used c A y ∩ U3) ∪ (used c A y ∩ F4) ⊆ used c A y)
        rw [card_union_of_disjoint hd] at hu; clear * - hu hU3_ge2 hF4_ge4; omega
      have hac3 : 3 ≤ ac A y := by
        have hdb := d_bound hM y; have hsp := residual_split hA y; have huc := used_card hc hA y
        clear * - hdb hsp huc hry2 huy6; omega
      have hsplit : ac A y = (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card + (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card := by
        have hd : Disjoint (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1) (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1) :=
          disjoint_left.mpr fun q h1 h2 => disjoint_left.mp hFU.1 (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
        have hu : (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1) ∪ (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1) = ai A y := by
          ext q; simp only [ai, mem_union, mem_filter]
          constructor
          · rintro (⟨h1, _, h3⟩ | ⟨h1, _, h3⟩) <;> exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩
            have hm : q.2 ∈ F4 ∪ U3 := by rw [hFU.2.1]; exact mem_univ _
            rcases mem_union.mp hm with hf | hu'; exact Or.inr ⟨h1, hf, h3⟩; exact Or.inl ⟨h1, hu', h3⟩
        rw [← card_union_of_disjoint hd, hu]; rfl
      let AF4y := A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1
      have hF4_le : AF4y.card ≤ mpF - b2n (Nat.blt 0 pV) := by
        let S := (univ : Finset (Fin 5)).filter fun j => j ≠ k ∧ 0 < match j.1 with | 0 => pz0 | 1 => pz1 | 2 => pz2 | 3 => pz3 | _ => pz4
        have hmap : ∀ q ∈ AF4y, ∃ j ∈ S, ws j ∈ q.1 := fun q hq => by
          obtain ⟨hqA, hqF, hyq⟩ := mem_filter.mp hq
          obtain ⟨z, hzy, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hyq
          have hzY : z ∉ Y := fun hzY => hnoAY q hqA hqF (by rw [hqe]; intro u hu; rcases (show u = y ∨ u = z by simpa using hu) with rfl | rfl; exact hyY; exact hzY)
          have hzx : z ≠ x := fun h => hno_xY y hyY q hqA ⟨h ▸ hqe ▸ by simp, hyq⟩
          have hzW : z ∈ W := by
            rcases mem_union.mp (hun_V ▸ mem_univ z) with h1 | hW'
            · rcases mem_insert.mp h1 with rfl | hY'; exact (hzx rfl).elim; exact (hzY hY').elim
            · exact hW'
          have hzwk : z ≠ ws k := fun h => (mem_sdiff.mp he_wy).2 (mem_image.mpr ⟨q, hqA, by rw [hqe, h, Finset.pair_comm]⟩)
          rw [hWeq] at hzW
          have hexj : ∃ j : Fin 5, z = ws j := by
            rcases (show z = ws 0 ∨ z = ws 1 ∨ z = ws 2 ∨ z = ws 3 ∨ z = ws 4 by simpa using hzW) with rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
            · exact ⟨4, rfl⟩
          obtain ⟨j, rfl⟩ := hexj
          have hjk : j ≠ k := fun h => hzwk (congrArg ws h)
          have hposj : 0 < match j.1 with | 0 => pz0 | 1 => pz1 | 2 => pz2 | 3 => pz3 | _ => pz4 := by
            rw [← hpz j]; exact card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, hqF, hqe ▸ by simp, ⟨y, mem_inter.mpr ⟨hyq, hyY⟩⟩⟩⟩
          exact ⟨j, mem_filter.mpr ⟨mem_univ _, hjk, hposj⟩, hqe ▸ by simp⟩
        have hle_S : AF4y.card ≤ S.card := by
          choose f hfS hfw using fun q (hq : q ∈ AF4y) => hmap q hq
          have hinj : ∀ q1 (h1 : q1 ∈ AF4y) q2 (h2 : q2 ∈ AF4y), f q1 h1 = f q2 h2 → q1 = q2 := fun q1 h1 q2 h2 heq => by
            by_contra hne
            have hq1A := (mem_filter.mp h1).1; have hq2A := (mem_filter.mp h2).1
            have hy1 := (mem_filter.mp h1).2.2; have hy2 := (mem_filter.mp h2).2.2
            have hw1 := hfw q1 h1; have hw2 := heq ▸ hfw q2 h2
            have hne_wy : y ≠ ws (f q1 h1) := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ by rw [hWeq]; generalize f q1 h1 = j; fin_cases j <;> simp)
            have he1 : q1.1 = {y, ws (f q1 h1)} := by
              obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q1 hq1A).1) hy1
              rw [hz, (show ws (f q1 h1) = y ∨ ws (f q1 h1) = z by simpa [hz] using hw1).resolve_left hne_wy.symm]
            have he2 : q2.1 = {y, ws (f q1 h1)} := by
              obtain ⟨z, _, hz⟩ := ends (pair2 (hA.1 q2 hq2A).1) hy2
              rw [hz, (show ws (f q1 h1) = y ∨ ws (f q1 h1) = z by simpa [hz] using hw2).resolve_left hne_wy.symm]
            exact (hA.2 q1 hq1A q2 hq2A hne).1 (he1.trans he2.symm)
          exact card_le_card_of_injOn (fun q => if h : q ∈ AF4y then f q h else 0)
            (fun q hq => by dsimp only; have hq' : q ∈ AF4y := hq; rw [dif_pos hq']; exact Finset.mem_coe.mpr (hfS q hq'))
            (fun q1 h1 q2 h2 heq => by dsimp only at heq; have h1' : q1 ∈ AF4y := h1; have h2' : q2 ∈ AF4y := h2; rw [dif_pos h1', dif_pos h2'] at heq; exact hinj q1 h1' q2 h2' heq)
        have hScard : S.card = mpF - b2n (Nat.blt 0 pV) := by
          have hsum : S.card = ∑ j : Fin 5, if j ≠ k ∧ 0 < match j.1 with | 0 => pz0 | 1 => pz1 | 2 => pz2 | 3 => pz3 | _ => pz4 then 1 else 0 := by
            rw [← sum_filter, card_eq_sum_ones]
          rw [hsum, sa0_sum_fin5]
          have hblt : ∀ n : Nat, b2n (Nat.blt 0 n) = if 0 < n then 1 else 0 := fun n => by
            by_cases h : 0 < n; simp [b2n, Nat.blt_eq, h]; simp [b2n, Nat.blt_eq, h]
          dsimp only [mpF]; rw [hpV, hblt, hblt, hblt, hblt, hblt, hblt]
          have hval : (0 : Fin 5).1 = 0 ∧ (1 : Fin 5).1 = 1 ∧ (2 : Fin 5).1 = 2 ∧ (3 : Fin 5).1 = 3 ∧ (4 : Fin 5).1 = 4 := by decide
          fin_cases k <;> (
            simp only [ne_eq, Fin.ext_iff, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2,
              Nat.reduceEqDiff, eq_self_iff_true, not_true_eq_false, not_false_eq_true, false_and, true_and, ↓reduceIte]
            generalize (if 0 < pz0 then 1 else 0) = a0
            generalize (if 0 < pz1 then 1 else 0) = a1
            generalize (if 0 < pz2 then 1 else 0) = a2
            generalize (if 0 < pz3 then 1 else 0) = a3
            generalize (if 0 < pz4 then 1 else 0) = a4
            clear * -; omega)
        exact hle_S.trans_eq hScard
      dsimp only [AF4y] at hF4_le; clear * - hac3 hsplit hF4_le; omega
    calc nwV * (3 - (mpF - b2n (Nat.blt 0 pV)))
        ≤ (nb (remaining M A) (ws k) ∩ Y).card * (3 - (mpF - b2n (Nat.blt 0 pV))) := Nat.mul_le_mul_right _ hnwV
      _ = ∑ _y ∈ nb (remaining M A) (ws k) ∩ Y, (3 - (mpF - b2n (Nat.blt 0 pV))) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ nb (remaining M A) (ws k) ∩ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := sum_le_sum hpt
      _ ≤ ∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := sum_le_sum_of_subset inter_subset_right
  · rw [if_neg hcond]; exact Nat.zero_le _
lemma subA0_curMc2_R8 {L M : S} (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c)
    (hbal : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c')
    {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    {B1 B2 T0 : ↑(Triples M)} (hT0 : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    (hB1c : c B1 = is 1) (hB2c : c B2 = is 2) (htdx : td M x = 1)
    (hT0_only_x : ∀ T : ↑(Triples M), x ∈ T.1 → T = T0)
    {m1 m2 csz2 blkW t1 t2 : Nat}
    (hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    (hm1_pop : pop5 m1 = (B1.1 ∩ W).card) (hm2_pop : pop5 m2 = (B2.1 ∩ W).card)
    (ht1_eq : t1 = (B1.1 ∩ Y).card) (ht2_eq : t2 = (B2.1 ∩ Y).card)
    (hcsz2_0 : bit csz2 0 = false → csz c (is 1) = 1)
    (hcsz2_1 : bit csz2 1 = false → csz c (is 2) = 1)
    (hblkW : ∀ k : Fin 5, bit blkW k.1 = true →
      ((Triples M).attach.filter fun T => c T ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ T.1).card = 0)
    (hcond : csz c (is 3) = 1 ∨
      ((!bit csz2 0 && Nat.ble (pop5 m1 + t1 - pop5 (and5 m1 blkW)) 2) ||
       (!bit csz2 1 && Nat.ble (pop5 m2 + t2 - pop5 (and5 m2 blkW)) 2)) = true) :
    ∀ f ∈ a1a0_F4 M c A x p0, csz c f ≤ 2 := by
  have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
  have hno_x_F4 : ∀ f ∈ a1a0_F4 M c A x p0, ∀ T ∈ cblk c f, x ∉ T.1 := fun f hf T hT hxT => by
    have hTeq := hT0_only_x T hxT; subst hTeq
    have hf3 : f = is 3 := (mem_filter.mp hT).2.symm.trans hT0c
    exact disjoint_left.mp hFU.1 (hf3 ▸ hf) (by simp)
  have hby_B : ∀ (Bi : ↑(Triples M)) (col : I) (mi ti : Nat),
      c Bi = col → csz c col = 1 → x ∉ Bi.1 →
      (∀ k : Fin 5, bit mi k.1 = decide (ws k ∈ Bi.1)) →
      pop5 mi = (Bi.1 ∩ W).card → ti = (Bi.1 ∩ Y).card →
      pop5 mi + ti - pop5 (and5 mi blkW) ≤ 2 →
      ∀ f ∈ a1a0_F4 M c A x p0, csz c f ≤ 2 := fun Bi col mi ti hBic hcsz1 hxBi hmi_b hmi_p hti hle2 f hf => by
    by_contra hgt
    have hge3 : 3 ≤ csz c f := by clear * - hgt; omega
    have hhit : ∀ T ∈ cblk c f, (T.1 ∩ Bi.1).Nonempty := fun T hT => by
      have hne_cf : c T ≠ col := fun h => by
        have : csz c col = csz c f := by rw [← h, (mem_filter.mp hT).2]
        clear * - hcsz1 hge3 this; omega
      obtain ⟨U, hU, v, hv⟩ := rebalance_one hc hbal (T := T) (j := col) (by rw [(mem_filter.mp hT).2]; clear * - hcsz1 hge3; omega)
      have hUBi : U = Bi := by
        obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
        have hBm : Bi ∈ cblk c col := mem_filter.mpr ⟨mem_attach _ _, hBic⟩
        exact (mem_singleton.mp (hZ ▸ hU)).trans (mem_singleton.mp (hZ ▸ hBm)).symm
      exact ⟨v, hUBi ▸ hv⟩
    let SW := (Bi.1 ∩ W).filter fun w => ∃ k : Fin 5, w = ws k ∧ bit blkW k.1 = false
    let Shit := (Bi.1 ∩ Y) ∪ SW
    have hShit_card : Shit.card ≤ 2 := by
      have hSW_card : SW.card + pop5 (and5 mi blkW) = pop5 mi := by
        have h1 : (Bi.1 ∩ W).card = SW.card + ((Bi.1 ∩ W).filter fun w => ∃ k : Fin 5, w = ws k ∧ bit blkW k.1 = true).card := by
          have hd : Disjoint SW ((Bi.1 ∩ W).filter fun w => ∃ k : Fin 5, w = ws k ∧ bit blkW k.1 = true) :=
            disjoint_left.mpr fun w h1 h2 => by
              obtain ⟨_, k1, rfl, hf1⟩ := mem_filter.mp h1; obtain ⟨_, k2, heq, ht2⟩ := mem_filter.mp h2
              have := hws_inj heq; subst this; exact Bool.false_ne_true (hf1.symm.trans ht2)
          have hu : SW ∪ ((Bi.1 ∩ W).filter fun w => ∃ k : Fin 5, w = ws k ∧ bit blkW k.1 = true) = Bi.1 ∩ W := by
            ext w; simp only [SW, mem_union, mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hw
              have hwW := (mem_inter.mp hw).2; rw [hWeq] at hwW
              have hexk : ∃ k : Fin 5, w = ws k := by
                rcases (show w = ws 0 ∨ w = ws 1 ∨ w = ws 2 ∨ w = ws 3 ∨ w = ws 4 by simpa using hwW) with rfl | rfl | rfl | rfl | rfl
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩
                · exact ⟨3, rfl⟩
                · exact ⟨4, rfl⟩
              obtain ⟨k, rfl⟩ := hexk
              cases hb : bit blkW k.1; exact Or.inl ⟨hw, k, rfl, hb⟩; exact Or.inr ⟨hw, k, rfl, hb⟩
          calc (Bi.1 ∩ W).card = (SW ∪ ((Bi.1 ∩ W).filter fun w => ∃ k : Fin 5, w = ws k ∧ bit blkW k.1 = true)).card := by rw [hu]
            _ = SW.card + ((Bi.1 ∩ W).filter fun w => ∃ k : Fin 5, w = ws k ∧ bit blkW k.1 = true).card := card_union_of_disjoint hd
        have h2 : ((Bi.1 ∩ W).filter fun w => ∃ k : Fin 5, w = ws k ∧ bit blkW k.1 = true).card = pop5 (and5 mi blkW) := by
          have heqW : (Bi.1 ∩ W).filter (fun w => ∃ k : Fin 5, w = ws k ∧ bit blkW k.1 = true) =
              W.filter (fun w => w ∈ Bi.1 ∧ ∃ k : Fin 5, w = ws k ∧ bit blkW k.1 = true) := by
            ext w; simp [mem_filter, mem_inter, and_comm, and_assoc]
          rw [heqW, sa0_filter_W hws_inj hWeq]
          have hand_b : ∀ k : Fin 5, bit (and5 mi blkW) k.1 = (bit mi k.1 && bit blkW k.1) := fun k => by
            have hb := sa0_bit_mk5 (bit mi 0 && bit blkW 0) (bit mi 1 && bit blkW 1) (bit mi 2 && bit blkW 2) (bit mi 3 && bit blkW 3) (bit mi 4 && bit blkW 4)
            unfold and5; fin_cases k; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2.1; exact hb.2.2.2.2.1; exact hb.2.2.2.2.2
          have hterm : ∀ k : Fin 5, decide (ws k ∈ Bi.1 ∧ ∃ j : Fin 5, ws k = ws j ∧ bit blkW j.1 = true) = bit (and5 mi blkW) k.1 := fun k => by
            rw [hand_b k, hmi_b k]
            by_cases h1' : ws k ∈ Bi.1 <;> cases h2' : bit blkW k.1
            · rw [decide_eq_true h1', Bool.true_and]; exact decide_eq_false fun ⟨_, j, hj, hb⟩ => Bool.false_ne_true (h2'.symm.trans (by rw [hws_inj hj]; exact hb))
            · rw [decide_eq_true h1', Bool.true_and]; exact decide_eq_true ⟨h1', k, rfl, h2'⟩
            · rw [decide_eq_false h1', Bool.false_and]; exact decide_eq_false fun h => h1' h.1
            · rw [decide_eq_false h1', Bool.false_and]; exact decide_eq_false fun h => h1' h.1
          have t0 : decide (ws 0 ∈ Bi.1 ∧ ∃ j : Fin 5, ws 0 = ws j ∧ bit blkW j.1 = true) = bit (and5 mi blkW) 0 := hterm 0
          have t1 : decide (ws 1 ∈ Bi.1 ∧ ∃ j : Fin 5, ws 1 = ws j ∧ bit blkW j.1 = true) = bit (and5 mi blkW) 1 := hterm 1
          have t2 : decide (ws 2 ∈ Bi.1 ∧ ∃ j : Fin 5, ws 2 = ws j ∧ bit blkW j.1 = true) = bit (and5 mi blkW) 2 := hterm 2
          have t3 : decide (ws 3 ∈ Bi.1 ∧ ∃ j : Fin 5, ws 3 = ws j ∧ bit blkW j.1 = true) = bit (and5 mi blkW) 3 := hterm 3
          have t4 : decide (ws 4 ∈ Bi.1 ∧ ∃ j : Fin 5, ws 4 = ws j ∧ bit blkW j.1 = true) = bit (and5 mi blkW) 4 := hterm 4
          unfold pop5; rw [t0, t1, t2, t3, t4]
        clear * - h1 h2 hmi_p; omega
      have hcu := card_union_le (Bi.1 ∩ Y) SW
      dsimp only [Shit]; clear * - hcu hSW_card hti hle2; omega
    have hhit_Shit : ∀ T ∈ cblk c f, (T.1 ∩ Shit).Nonempty := fun T hT => by
      obtain ⟨v, hv⟩ := hhit T hT
      obtain ⟨hvT, hvBi⟩ := mem_inter.mp hv
      have hvx : v ≠ x := fun h => hxBi (h ▸ hvBi)
      rcases mem_union.mp (hun_V ▸ mem_univ v) with h1' | hvW
      · exact ⟨v, mem_inter.mpr ⟨hvT, mem_union_left _ (mem_inter.mpr ⟨hvBi, (mem_insert.mp h1').resolve_left hvx⟩)⟩⟩
      · have hexk : ∃ k : Fin 5, v = ws k := by
          rw [hWeq] at hvW
          rcases (show v = ws 0 ∨ v = ws 1 ∨ v = ws 2 ∨ v = ws 3 ∨ v = ws 4 by simpa using hvW) with rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        obtain ⟨k, rfl⟩ := hexk
        have hbf : bit blkW k.1 = false := by
          cases hb : bit blkW k.1; rfl
          exfalso; have hz := hblkW k hb
          have hpos' : 0 < ((Triples M).attach.filter fun U => c U ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ U.1).card :=
            card_pos.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hT).2.symm ▸ hf, hvT⟩⟩
          clear * - hz hpos'; omega
        exact ⟨ws k, mem_inter.mpr ⟨hvT, mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hvBi, hvW⟩, k, rfl, hbf⟩)⟩⟩
    choose g hg using fun T (hT : T ∈ cblk c f) => hhit_Shit T hT
    have hle_Shit : (cblk c f).card ≤ Shit.card :=
      card_le_card_of_injOn (fun T => if h : T ∈ cblk c f then g T h else x)
        (fun T hT => by dsimp only; have hT' : T ∈ cblk c f := hT; rw [dif_pos hT']; exact Finset.mem_coe.mpr (mem_inter.mp (hg T hT')).2)
        (fun T1 h1 T2 h2 heq => by
          dsimp only at heq; have h1' : T1 ∈ cblk c f := h1; have h2' : T2 ∈ cblk c f := h2
          rw [dif_pos h1', dif_pos h2'] at heq; by_contra hne
          exact hc T1 T2 hne ⟨g T1 h1', mem_inter.mpr ⟨(mem_inter.mp (hg T1 h1')).1, heq ▸ (mem_inter.mp (hg T2 h2')).1⟩⟩
            ((mem_filter.mp h1').2.trans (mem_filter.mp h2').2.symm))
    have : csz c f ≤ 2 := hle_Shit.trans hShit_card
    clear * - hge3 this; omega
  rcases hcond with h1 | h2
  · have hcsz := (a1a0_csz3_eq1 hM hno6 hc hbal htdx hT0 (hT0c ▸ h1)).2.2.2
    intro f hf
    have hne : f ≠ c T0 := fun h => disjoint_left.mp hFU.1 hf (by rw [h, hT0c]; simp)
    exact hcsz f hne (hno_x_F4 f hf)
  · rcases Bool.or_eq_true_iff.mp h2 with hb1 | hb2
    · obtain ⟨h0, hle⟩ := Bool.and_eq_true_iff.mp hb1
      have hc1 : csz c (is 1) = 1 := hcsz2_0 (by simpa using h0)
      have hxB1 : x ∉ B1.1 := fun hxB => by
        have := hT0_only_x B1 hxB; subst this; exact his_inj.ne (by decide : (1 : Fin 4) ≠ 3) (hB1c.symm.trans hT0c)
      exact hby_B B1 (is 1) m1 t1 hB1c hc1 hxB1 hm1_bit hm1_pop ht1_eq (Nat.ble_eq.mp hle)
    · obtain ⟨h1', hle⟩ := Bool.and_eq_true_iff.mp hb2
      have hc2 : csz c (is 2) = 1 := hcsz2_1 (by simpa using h1')
      have hxB2 : x ∉ B2.1 := fun hxB => by
        have := hT0_only_x B2 hxB; subst this; exact his_inj.ne (by decide : (2 : Fin 4) ≠ 3) (hB2c.symm.trans hT0c)
      exact hby_B B2 (is 2) m2 t2 hB2c hc2 hxB2 hm2_bit hm2_pop ht2_eq (Nat.ble_eq.mp hle)
lemma subA0_f345_bounds {M : S} {c : Paint M 7} {A : Assign} {x : V} {p0 : Entry} {Y : B}
    {P R_act exT pdA sp_act c2U3 : Nat}
    (hRF4_card : ((Triples M).attach.filter fun T => c T ∈ a1a0_F4 M c A x p0).card = R_act)
    (hRF4_Y : ∑ T ∈ (Triples M).attach.filter (fun T => c T ∈ a1a0_F4 M c A x p0), (T.1 ∩ Y).card = 24 - P)
    (hY15 : c2U3 + (∑ T ∈ (Triples M).attach.filter (fun T => c T ∈ a1a0_F4 M c A x p0), (T.1 ∩ Y).card.choose 2) ≤ 15)
    (hpdA_sp : 15 + pdA ≤ sp_act)
    (hsp126 : sp_act + 6 * (R_act + 3 + exT) ≤ 126) :
    pdA + 80 - 4 * P ≤ 107 - 2 * c2U3 - 6 * exT ∧
    pdA + 60 - 3 * P ≤ 96 - c2U3 - 6 * exT ∧
    pdA + 120 - 6 * P ≤ 159 - 6 * c2U3 - 6 * exT := by
  let RF4 := (Triples M).attach.filter fun T => c T ∈ a1a0_F4 M c A x p0
  have h1 : ∑ T ∈ RF4, (T.1 ∩ Y).card ≤ (∑ T ∈ RF4, (T.1 ∩ Y).card.choose 2) + R_act := by
    calc ∑ T ∈ RF4, (T.1 ∩ Y).card
        ≤ ∑ T ∈ RF4, ((T.1 ∩ Y).card.choose 2 + 1) := sum_le_sum fun T _ => (sa0_c2_linear_ineq _).1
      _ = (∑ T ∈ RF4, (T.1 ∩ Y).card.choose 2) + R_act := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hRF4_card]
  have h2 : 2 * ∑ T ∈ RF4, (T.1 ∩ Y).card ≤ (∑ T ∈ RF4, (T.1 ∩ Y).card.choose 2) + 3 * R_act := by
    calc 2 * ∑ T ∈ RF4, (T.1 ∩ Y).card
        = ∑ T ∈ RF4, 2 * (T.1 ∩ Y).card := mul_sum _ _ _
      _ ≤ ∑ T ∈ RF4, ((T.1 ∩ Y).card.choose 2 + 3) := sum_le_sum fun T _ => (sa0_c2_linear_ineq _).2.1
      _ = (∑ T ∈ RF4, (T.1 ∩ Y).card.choose 2) + 3 * R_act := by rw [sum_add_distrib, sum_const, smul_eq_mul, hRF4_card, mul_comm]
  have h3 : 3 * ∑ T ∈ RF4, (T.1 ∩ Y).card ≤ (∑ T ∈ RF4, (T.1 ∩ Y).card.choose 2) + 6 * R_act := by
    calc 3 * ∑ T ∈ RF4, (T.1 ∩ Y).card
        = ∑ T ∈ RF4, 3 * (T.1 ∩ Y).card := mul_sum _ _ _
      _ ≤ ∑ T ∈ RF4, ((T.1 ∩ Y).card.choose 2 + 6) := sum_le_sum fun T _ => (sa0_c2_linear_ineq _).2.2
      _ = (∑ T ∈ RF4, (T.1 ∩ Y).card.choose 2) + 6 * R_act := by rw [sum_add_distrib, sum_const, smul_eq_mul, hRF4_card, mul_comm]
  rw [hRF4_Y] at h1 h2 h3
  dsimp only [RF4] at h1 h2 h3
  clear * - h1 h2 h3 hY15 hpdA_sp hsp126
  refine ⟨by omega, by omega, by omega⟩
lemma subA0_nv_bound {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {x : V} {ws : Fin 5 → V} {is : Fin 4 → I}
    {Y W : B} (hYeq : Y = nb (remaining M A) x) (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0)) (hA0 : (({x, ws 0} : B), is 0) ∈ A)
    {f0 : I} (hf0x : f0 ∉ used c A x) (hf0w0 : f0 ∉ used c A (ws 0))
    (hrx : rdeg M A x = 6)
    (k : Fin 5) {o : EOpt}
    (hp_eq : (EOpt.p o) = (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card)
    (hr_eq : 0 < (EOpt.p o) → (EOpt.r o) = rdeg M A (ws k))
    (hnw_le : (EOpt.nw o) ≤ (nb (remaining M A) (ws k) ∩ Y).card)
    (hnv_eq : (EOpt.nv o) = (EOpt.nw o) + if (EOpt.r o) == 5 then (EOpt.p o) else 0)
    {col : I} (hcol_not : col ∉ used c A (ws k)) :
    (EOpt.nv o) ≤ (Y.filter fun y => col ∈ used c A y).card := by
  have hnb_sub : nb (remaining M A) (ws k) ∩ Y ⊆ Y.filter fun y => col ∈ used c A y := fun y hy => by
    obtain ⟨hyn, hyY⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨hyY, (mem_union.mp (no_add hA hmin (mem_nb.mp hyn) ▸ mem_univ col)).resolve_left hcol_not⟩
  by_cases h5 : (EOpt.r o) = 5 ∧ 0 < (EOpt.p o)
  · have hr5 : rdeg M A (ws k) = 5 := (hr_eq h5.2).symm.trans h5.1
    let pzS := A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
    let Ypz := pzS.biUnion fun q => q.1 ∩ Y
    have hwkW : ws k ∈ W := by rw [hWeq]; fin_cases k <;> simp
    have hwk_notY : ws k ∉ Y := fun h => disjoint_left.mp hdisj_YW h hwkW
    have hq_Y1 : ∀ q ∈ pzS, ∃ y ∈ Y, q.1 = {ws k, y} ∧ q.1 ∩ Y = {y} := fun q hq => by
      obtain ⟨hqA, _, hwkq, ⟨y, hy⟩⟩ := mem_filter.mp hq
      obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
      have hne : y ≠ ws k := fun h => hwk_notY (h ▸ (mem_inter.mp hy).2)
      have hyz : y = z := (show y = ws k ∨ y = z by simpa [hqe] using (mem_inter.mp hy).1).resolve_left hne
      rw [← hyz] at hqe
      refine ⟨y, (mem_inter.mp hy).2, hqe, ?_⟩
      ext u; simp only [mem_inter, mem_singleton, hqe, mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => (hwk_notY (h ▸ h2)).elim) id, fun h => ⟨Or.inr h, h ▸ (mem_inter.mp hy).2⟩⟩
    have hYpz_card : Ypz.card = (EOpt.p o) := by
      have hdisj : (pzS : Set Entry).PairwiseDisjoint (fun q => q.1 ∩ Y) := fun q1 h1 q2 h2 hne => by
        change Disjoint _ _; rw [disjoint_left]; intro y hy1 hy2
        obtain ⟨y1, _, hq1, hi1⟩ := hq_Y1 q1 h1; obtain ⟨y2, _, hq2, hi2⟩ := hq_Y1 q2 h2
        dsimp only at hy1 hy2; rw [hi1, mem_singleton] at hy1; rw [hi2, mem_singleton] at hy2
        exact (hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).1 (by rw [hq1, hq2, ← hy1, ← hy2])
      rw [card_biUnion hdisj, hp_eq]
      calc ∑ q ∈ pzS, (q.1 ∩ Y).card = ∑ _q ∈ pzS, 1 := sum_congr rfl fun q hq => by obtain ⟨y, _, _, hi⟩ := hq_Y1 q hq; rw [hi, card_singleton]
        _ = pzS.card := by rw [sum_const, smul_eq_mul, mul_one]
    have hdisj_EY : Disjoint (nb (remaining M A) (ws k) ∩ Y) Ypz := disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp h2
      obtain ⟨y0, _, hqe, hi⟩ := hq_Y1 q hq
      rw [hi, mem_singleton] at hyq; subst hyq
      exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).2 (mem_image.mpr ⟨q, (mem_filter.mp hq).1, hqe⟩)
    have hYpz_sub : Ypz ⊆ Y.filter fun y => col ∈ used c A y := fun y hy => by
      obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp hy
      obtain ⟨y0, hyY, hqe, hi⟩ := hq_Y1 q hq
      rw [hi, mem_singleton] at hyq; subst hyq
      refine mem_filter.mpr ⟨hyY, ?_⟩
      by_contra hcol_not_y
      have hqA := (mem_filter.mp hq).1
      have hqF4 := (mem_filter.mp hq).2.1
      have hq' : (({ws k, y} : B), q.2) ∈ A := (Prod.ext hqe.symm rfl : ({ws k, y}, q.2) = q) ▸ hqA
      obtain ⟨hD, hrem, _, hphi, hq2_not_w, hother⟩ := recolor_preserve_phi hA hq' hcol_not hcol_not_y
      have hq'' : (({y, ws k} : B), q.2) ∈ A := (Prod.ext (hqe.trans (Finset.pair_comm (ws k) y)).symm rfl : ({y, ws k}, q.2) = q) ▸ hqA
      obtain ⟨hD2, hrem2, _, hphi2, hq2_not_y, hother2⟩ := recolor_preserve_phi hA hq'' hcol_not_y hcol_not
      let D := insert (({y, ws k} : B), col) (A.erase (({y, ws k} : B), q.2))
      have hxyD : ({x, y} : B) ∈ remaining M D := hrem2.symm ▸ mem_nb.mp (hYeq ▸ hyY)
      have hminD : ∀ F, Valid c F → phi M D ≤ phi M F := fun F hF => hphi2.symm ▸ hmin F hF
      have hyx : y ≠ x := (mem_pair_ne (mem_sdiff.mp (mem_nb.mp (hYeq ▸ hyY))).1).symm
      have hwkx : ws k ≠ x := fun h => by
        have := h ▸ hq''; exact (mem_sdiff.mp (mem_nb.mp (hYeq ▸ hyY))).2 (mem_image.mpr ⟨_, this, Finset.pair_comm _ _⟩)
      have huxD : used c D x = used c A x := hother2 x hyx.symm hwkx.symm
      rcases mem_insert.mp (hp0_eq ▸ hqF4) with hq0 | hqF0
      · dsimp only at hq0
        have hwk0 : ws k ≠ ws 0 := fun h => by
          have hne_q : (({y, ws k} : B), q.2) ≠ (({x, ws 0} : B), is 0) := fun he => by
            have hf : ({y, ws k} : B) = {x, ws 0} := congrArg Prod.fst he
            have : y ∈ ({x, ws 0} : B) := by rw [← hf]; simp
            rcases (show y = x ∨ y = ws 0 by simpa using this) with rfl | rfl
            · exact hyx rfl
            · exact disjoint_left.mp hdisj_YW hyY (by rw [hWeq]; simp)
          exact disjoint_left.mp ((hA.2 _ hq'' _ hA0 hne_q).2 hq0) (by simp : ws k ∈ ({y, ws k} : B)) (by rw [h]; simp)
        have hyw0 : y ≠ ws 0 := fun h => disjoint_left.mp hdisj_YW hyY (h ▸ by rw [hWeq]; simp)
        have hA0D : (({x, ws 0} : B), is 0) ∈ D := mem_insert_of_mem (mem_erase.mpr ⟨fun he => hwk0 (by
          have hf : ({x, ws 0} : B) = {y, ws k} := congrArg Prod.fst he
          have : ws k ∈ ({x, ws 0} : B) := by rw [hf]; simp
          exact (show ws k = x ∨ ws k = ws 0 by simpa using this).resolve_left hwkx), hA0⟩)
        have hf0xD : f0 ∉ used c D x := huxD ▸ hf0x
        have hf0w0D : f0 ∉ used c D (ws 0) := (hother2 (ws 0) hyw0.symm hwk0.symm) ▸ hf0w0
        obtain ⟨hD3, hrem3, _, hphi3, hi0x, hother3⟩ := recolor_preserve_phi hD2 hA0D hf0xD hf0w0D
        have hun3 := no_add hD3 (fun F hF => hphi3.symm ▸ hminD F hF) (hrem3.symm ▸ hxyD)
        have hy_i0 := (mem_union.mp (hun3 ▸ mem_univ (is 0))).resolve_left hi0x
        rw [hother3 y hyx hyw0] at hy_i0
        exact hq2_not_y (hq0 ▸ hy_i0)
      · have hun2 := no_add hD2 hminD hxyD
        have hq2x : q.2 ∉ used c D x := huxD ▸ (mem_sdiff.mp hqF0).2
        exact hq2_not_y ((mem_union.mp (hun2 ▸ mem_univ q.2)).resolve_left hq2x)
    have hcu := card_le_card (union_subset hnb_sub hYpz_sub)
    rw [card_union_of_disjoint hdisj_EY, hYpz_card] at hcu
    rw [hnv_eq, show ((EOpt.r o) == 5) = true from beq_iff_eq.mpr h5.1, if_pos rfl]
    clear * - hcu hnw_le; omega
  · have hnv_le : (EOpt.nv o) ≤ (EOpt.nw o) := by
      rw [hnv_eq]; by_cases hr5 : (EOpt.r o) = 5
      · have hp0 : (EOpt.p o) = 0 := by clear * - h5 hr5; omega
        rw [hp0]; simp
      · simp [beq_eq_false_iff_ne.mpr hr5]
    exact hnv_le.trans (hnw_le.trans (card_le_card hnb_sub))
lemma subA0_solo_U3 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (hYcard : Y.card = 6)
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    (hA1 : (({x, ws 1} : B), is 1) ∈ A) (hA2 : (({x, ws 2} : B), is 2) ∈ A)
    {B1 B2 T0 : ↑(Triples M)} (hT0 : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    (hB1c : c B1 = is 1) (hB2c : c B2 = is 2)
    {m1 m2 badE csz2 fu0 fu1 fu2 fu3 fu4 : Nat}
    (hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    (hbadE_U3 : ∀ a b : Fin 5, a ≠ b →
      (∃ q ∈ A, q.2 ∈ ({is 1, is 2, is 3} : Finset I) ∧ q.1 = {ws a, ws b}) → bit badE (edgeIdx a.1 b.1) = false)
    (hfu_eq : ∀ k : Fin 5, ∀ j : Fin 3,
      bit (match k.1 with | 0 => fu0 | 1 => fu1 | 2 => fu2 | 3 => fu3 | _ => fu4) j.1 =
      (decide (is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k)) && !bit (buW m1 m2 k.1) j.1 && !bit csz2 j.1))
    (hfu_ex : ∀ k : Fin 5, ∀ j : Fin 3,
      bit (match k.1 with | 0 => fu0 | 1 => fu1 | 2 => fu2 | 3 => fu3 | _ => fu4) j.1 = true →
      ∃ q ∈ A, q.2 = is ⟨j.1 + 1, by omega⟩ ∧ ws k ∈ q.1 ∧ x ∉ q.1) :
    (∀ (k : Fin 5) (j : Fin 3),
      (let nm := b2n (bit fu0 j.1) + b2n (bit fu1 j.1) * 2 + b2n (bit fu2 j.1) * 4 + b2n (bit fu3 j.1) * 8 + b2n (bit fu4 j.1) * 16
       bit nm k.1 = true ∧
       ((k.1 != 0 && bit nm 0 && !bit badE (edgeIdx k.1 0)) ||
        (k.1 != 1 && bit nm 1 && !bit badE (edgeIdx k.1 1)) ||
        (k.1 != 2 && bit nm 2 && !bit badE (edgeIdx k.1 2)) ||
        (k.1 != 3 && bit nm 3 && !bit badE (edgeIdx k.1 3)) ||
        (k.1 != 4 && bit nm 4 && !bit badE (edgeIdx k.1 4))) = false) →
      ∃ q ∈ A, q.2 = is ⟨j.1 + 1, by omega⟩ ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty) ∧
    (∀ k : Fin 5,
      needYv fu0 fu1 fu2 fu3 fu4 badE k.1 +
      (nb (remaining M A) (ws k) ∩ Y).card +
      (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card +
      ((if bit m1 k.1 then (B1.1 ∩ Y).card else 0) + (if bit m2 k.1 then (B2.1 ∩ Y).card else 0)) ≤ 6) ∧
    (∀ j : Fin 3,
      forcedAYc fu0 fu1 fu2 fu3 fu4 badE j.1 ≤
      (A.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩ ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card) := by
  have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
  have hbu_false : ∀ (u : Fin 5) (j : Fin 3) (q : Entry), q ∈ A → q.2 = is ⟨j.1 + 1, by omega⟩ → ws u ∈ q.1 → x ∉ q.1 →
      bit (buW m1 m2 u.1) j.1 = false := fun u j q hqA hqc hwuq hxq => by
    have hbu_bits := sa0_buW_bits m1 m2 u.1 u.isLt
    by_contra hb
    have hbt : bit (buW m1 m2 u.1) j.1 = true := Bool.eq_true_of_not_eq_false hb
    fin_cases j
    · rcases hbu_bits.2.1 hbt with hu1 | hm1
      · have hu1' : u = 1 := Fin.ext hu1; subst hu1'
        have hqne : q ≠ ({x, ws 1}, is 1) := fun he => hxq (by rw [congrArg Prod.fst he]; simp)
        exact disjoint_left.mp ((hA.2 q hqA _ hA1 hqne).2 hqc) hwuq (by simp)
      · have hB1u : ws u ∈ B1.1 := of_decide_eq_true ((hm1_bit u).symm.trans hm1)
        exact disjoint_left.mp ((hA.1 q hqA).2 B1 (hB1c.trans hqc.symm)) hB1u hwuq
    · rcases hbu_bits.2.2.1 hbt with hu2 | hm2
      · have hu2' : u = 2 := Fin.ext hu2; subst hu2'
        have hqne : q ≠ ({x, ws 2}, is 2) := fun he => hxq (by rw [congrArg Prod.fst he]; simp)
        exact disjoint_left.mp ((hA.2 q hqA _ hA2 hqne).2 hqc) hwuq (by simp)
      · have hB2u : ws u ∈ B2.1 := of_decide_eq_true ((hm2_bit u).symm.trans hm2)
        exact disjoint_left.mp ((hA.1 q hqA).2 B2 (hB2c.trans hqc.symm)) hB2u hwuq
    · rcases hbu_bits.2.2.2 hbt with hu3 | hu4
      · have hu3' : u = 3 := Fin.ext hu3; subst hu3'
        exact disjoint_left.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) (by rw [hT0]; simp) hwuq
      · have hu4' : u = 4 := Fin.ext hu4; subst hu4'
        exact disjoint_left.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) (by rw [hT0]; simp) hwuq
  have hsolo_ex : ∀ (k : Fin 5) (j : Fin 3),
      (let nm := b2n (bit fu0 j.1) + b2n (bit fu1 j.1) * 2 + b2n (bit fu2 j.1) * 4 + b2n (bit fu3 j.1) * 8 + b2n (bit fu4 j.1) * 16
       bit nm k.1 = true ∧
       ((k.1 != 0 && bit nm 0 && !bit badE (edgeIdx k.1 0)) ||
        (k.1 != 1 && bit nm 1 && !bit badE (edgeIdx k.1 1)) ||
        (k.1 != 2 && bit nm 2 && !bit badE (edgeIdx k.1 2)) ||
        (k.1 != 3 && bit nm 3 && !bit badE (edgeIdx k.1 3)) ||
        (k.1 != 4 && bit nm 4 && !bit badE (edgeIdx k.1 4))) = false) →
      ∃ q ∈ A, q.2 = is ⟨j.1 + 1, by omega⟩ ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty := fun k j ⟨hnm_k, hnoW⟩ => by
    have hnm_b := sa0_bit_mk5 (bit fu0 j.1) (bit fu1 j.1) (bit fu2 j.1) (bit fu3 j.1) (bit fu4 j.1)
    have hnm_at : ∀ u : Fin 5, bit (b2n (bit fu0 j.1) + b2n (bit fu1 j.1) * 2 + b2n (bit fu2 j.1) * 4 + b2n (bit fu3 j.1) * 8 + b2n (bit fu4 j.1) * 16) u.1 =
        bit (match u.1 with | 0 => fu0 | 1 => fu1 | 2 => fu2 | 3 => fu3 | _ => fu4) j.1 := fun u => by
      fin_cases u; exact hnm_b.2.1; exact hnm_b.2.2.1; exact hnm_b.2.2.2.1; exact hnm_b.2.2.2.2.1; exact hnm_b.2.2.2.2.2
    have hfu_k : bit (match k.1 with | 0 => fu0 | 1 => fu1 | 2 => fu2 | 3 => fu3 | _ => fu4) j.1 = true := (hnm_at k).symm.trans hnm_k
    have hcsz2_f : bit csz2 j.1 = false := by
      rw [hfu_eq k j] at hfu_k; simpa using (Bool.and_eq_true_iff.mp hfu_k).2
    obtain ⟨q, hqA, hqc, hwkq, hxq⟩ := hfu_ex k j hfu_k
    obtain ⟨z, hzk, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
    have hzx : z ≠ x := fun h => hxq (h ▸ hqe ▸ by simp)
    have hz_notW : z ∉ W := fun hzW => by
      rw [hWeq] at hzW
      have hexu : ∃ u : Fin 5, z = ws u := by
        rcases (show z = ws 0 ∨ z = ws 1 ∨ z = ws 2 ∨ z = ws 3 ∨ z = ws 4 by simpa using hzW) with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
      obtain ⟨u, rfl⟩ := hexu
      have hku : k ≠ u := fun h => hzk (congrArg ws h.symm)
      have hqU3 : q.2 ∈ ({is 1, is 2, is 3} : Finset I) := by rw [hqc]; fin_cases j <;> simp
      have hbad := hbadE_U3 k u hku ⟨q, hqA, hqU3, hqe⟩
      have hu_used : is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws u) := mem_union_right _ (mem_pc.mpr ⟨q, hqA, hqe ▸ by simp, hqc⟩)
      have hbu_f := hbu_false u j q hqA hqc (hqe ▸ by simp) hxq
      have hfu_u : bit (match u.1 with | 0 => fu0 | 1 => fu1 | 2 => fu2 | 3 => fu3 | _ => fu4) j.1 = true := by
        rw [hfu_eq u j, decide_eq_true hu_used, hbu_f, hcsz2_f]; rfl
      have hnm_u : bit (b2n (bit fu0 j.1) + b2n (bit fu1 j.1) * 2 + b2n (bit fu2 j.1) * 4 + b2n (bit fu3 j.1) * 8 + b2n (bit fu4 j.1) * 16) u.1 = true :=
        (hnm_at u).trans hfu_u
      have hne_val : (k.1 != u.1) = true := by simp [Fin.val_ne_of_ne hku]
      have htrue_u : (k.1 != u.1 && bit (b2n (bit fu0 j.1) + b2n (bit fu1 j.1) * 2 + b2n (bit fu2 j.1) * 4 + b2n (bit fu3 j.1) * 8 + b2n (bit fu4 j.1) * 16) u.1 && !bit badE (edgeIdx k.1 u.1)) = true := by
        rw [hne_val, hnm_u, hbad]; rfl
      fin_cases u <;> simp [htrue_u] at hnoW
    have hzY : z ∈ Y := by
      rcases mem_union.mp (hun_V ▸ mem_univ z) with h1 | hW'
      · exact (mem_insert.mp h1).resolve_left hzx
      · exact (hz_notW hW').elim
    exact ⟨q, hqA, hqc, hwkq, ⟨z, mem_inter.mpr ⟨hqe ▸ by simp, hzY⟩⟩⟩
  refine ⟨hsolo_ex, fun k => ?_, fun j => ?_⟩
  ·
    let AY_U3 := A.filter fun q => q.2 ∈ ({is 1, is 2, is 3} : Finset I) ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
    let pzS := A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
    let Y_u3 := AY_U3.biUnion fun q => q.1 ∩ Y
    let Y_pz := pzS.biUnion fun q => q.1 ∩ Y
    let Y_eb := nb (remaining M A) (ws k) ∩ Y
    let Y_b1 := if ws k ∈ B1.1 then B1.1 ∩ Y else ∅
    let Y_b2 := if ws k ∈ B2.1 then B2.1 ∩ Y else ∅
    have hwkW : ws k ∈ W := by rw [hWeq]; fin_cases k <;> simp
    have hwk_notY : ws k ∉ Y := fun h => disjoint_left.mp hdisj_YW h hwkW
    have hq_Y1 : ∀ q ∈ A, ws k ∈ q.1 → (q.1 ∩ Y).Nonempty → ∃ y ∈ Y, q.1 = {ws k, y} ∧ q.1 ∩ Y = {y} := fun q hqA hwkq ⟨y, hy⟩ => by
      obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
      have hne : y ≠ ws k := fun h => hwk_notY (h ▸ (mem_inter.mp hy).2)
      have hyz : y = z := (show y = ws k ∨ y = z by simpa [hqe] using (mem_inter.mp hy).1).resolve_left hne
      rw [← hyz] at hqe
      refine ⟨y, (mem_inter.mp hy).2, hqe, ?_⟩
      ext u; simp only [mem_inter, mem_singleton, hqe, mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => (hwk_notY (h ▸ h2)).elim) id, fun h => ⟨Or.inr h, h ▸ (mem_inter.mp hy).2⟩⟩
    have hlinM : ∀ b1 ∈ M, ∀ b2 ∈ M, b1 ≠ b2 → (b1 ∩ b2).card ≤ 1 := fun b1 h1 b2 h2 hne =>
      QuadFrame.linear hL b1 (QuadCore.subset hM h1) b2 (QuadCore.subset hM h2) hne
    have hM_pair_disj : ∀ (e : B) (T : ↑(Triples M)), e ∈ Pairs M → ws k ∈ e → ws k ∈ T.1 → Disjoint (e ∩ Y) (T.1 ∩ Y) := fun e T heM hwke hwkT =>
      disjoint_left.mpr fun y h1 h2 => by
        have hne : e ≠ T.1 := fun h => by have h2' := pair2 heM; have h3 := (mem_filter.mp T.2).2; rw [h] at h2'; clear * - h2' h3; omega
        have hlin := hlinM e (mem_filter.mp heM).1 T.1 (mem_filter.mp T.2).1 hne
        have hwy : ws k ≠ y := fun h => hwk_notY (h ▸ (mem_inter.mp h1).2)
        have hc := card_le_card (insert_subset (mem_inter.mpr ⟨hwke, hwkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩)))
        rw [card_pair hwy] at hc; clear * - hlin hc; omega
    have hdisj_u3_pz : Disjoint Y_u3 Y_pz := disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨q1, hq1, hy1⟩ := mem_biUnion.mp h1; obtain ⟨q2, hq2, hy2⟩ := mem_biUnion.mp h2
      obtain ⟨y1, _, he1, hi1⟩ := hq_Y1 q1 (mem_filter.mp hq1).1 (mem_filter.mp hq1).2.2.1 (mem_filter.mp hq1).2.2.2
      obtain ⟨y2, _, he2, hi2⟩ := hq_Y1 q2 (mem_filter.mp hq2).1 (mem_filter.mp hq2).2.2.1 (mem_filter.mp hq2).2.2.2
      rw [hi1, mem_singleton] at hy1; rw [hi2, mem_singleton] at hy2
      have hne : q1 ≠ q2 := fun h => disjoint_left.mp hFU.1 (h ▸ (mem_filter.mp hq2).2.1) (mem_filter.mp hq1).2.1
      exact (hA.2 q1 (mem_filter.mp hq1).1 q2 (mem_filter.mp hq2).1 hne).1 (by rw [he1, he2, ← hy1, ← hy2])
    have hdisj_A_eb : ∀ (S0 : Assign), (∀ q ∈ S0, q ∈ A ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty) → Disjoint (S0.biUnion fun q => q.1 ∩ Y) Y_eb := fun S0 hS0 =>
      disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp h1
        obtain ⟨hqA, hwkq, hqY⟩ := hS0 q hq
        obtain ⟨y0, _, hqe, hi⟩ := hq_Y1 q hqA hwkq hqY
        rw [hi, mem_singleton] at hyq; subst hyq
        exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h2).1)).2 (mem_image.mpr ⟨q, hqA, hqe⟩)
    have hdisj_A_B : ∀ (S0 : Assign) (T : ↑(Triples M)), (∀ q ∈ S0, q ∈ A ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty) →
        Disjoint (S0.biUnion fun q => q.1 ∩ Y) (if ws k ∈ T.1 then T.1 ∩ Y else ∅) := fun S0 T hS0 => by
      split_ifs with hwkT
      · exact disjoint_left.mpr fun y h1 h2 => by
          obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp h1
          obtain ⟨hqA, hwkq, _⟩ := hS0 q hq
          exact disjoint_left.mp (hM_pair_disj q.1 T (hA.1 q hqA).1 hwkq hwkT) hyq h2
      · exact disjoint_empty_right _
    have hdisj_eb_B : ∀ (T : ↑(Triples M)), Disjoint Y_eb (if ws k ∈ T.1 then T.1 ∩ Y else ∅) := fun T => by
      split_ifs with hwkT
      · exact disjoint_left.mpr fun y h1 h2 =>
          disjoint_left.mp (hM_pair_disj {ws k, y} T (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1 (by simp) hwkT)
            (mem_inter.mpr ⟨by simp, (mem_inter.mp h1).2⟩) h2
      · exact disjoint_empty_right _
    have hdisj_b1_b2 : Disjoint Y_b1 Y_b2 := by
      dsimp only [Y_b1, Y_b2]; split_ifs with h1 h2
      · exact disjoint_left.mpr fun y hy1 hy2 => by
          have hne : B1.1 ≠ B2.1 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hB1c.symm.trans ((congrArg c (Subtype.ext h)).trans hB2c))
          have hlin := hlinM B1.1 (mem_filter.mp B1.2).1 B2.1 (mem_filter.mp B2.2).1 hne
          have hwy : ws k ≠ y := fun h => hwk_notY (h ▸ (mem_inter.mp hy1).2)
          have hc := card_le_card (insert_subset (mem_inter.mpr ⟨h1, h2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hy1).1, (mem_inter.mp hy2).1⟩)))
          rw [card_pair hwy] at hc; clear * - hlin hc; omega
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    have hcard_bi : ∀ (S0 : Assign), (∀ q ∈ S0, q ∈ A ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty) → (S0.biUnion fun q => q.1 ∩ Y).card = S0.card := fun S0 hS0 => by
      have hdisj : (S0 : Set Entry).PairwiseDisjoint (fun q => q.1 ∩ Y) := fun q1 h1 q2 h2 hne => by
        change Disjoint _ _; rw [disjoint_left]; intro y hy1 hy2
        obtain ⟨y1, _, he1, hi1⟩ := hq_Y1 q1 (hS0 q1 h1).1 (hS0 q1 h1).2.1 (hS0 q1 h1).2.2
        obtain ⟨y2, _, he2, hi2⟩ := hq_Y1 q2 (hS0 q2 h2).1 (hS0 q2 h2).2.1 (hS0 q2 h2).2.2
        dsimp only at hy1 hy2; rw [hi1, mem_singleton] at hy1; rw [hi2, mem_singleton] at hy2
        exact (hA.2 q1 (hS0 q1 h1).1 q2 (hS0 q2 h2).1 hne).1 (by rw [he1, he2, ← hy1, ← hy2])
      rw [card_biUnion hdisj]
      calc ∑ q ∈ S0, (q.1 ∩ Y).card = ∑ _q ∈ S0, 1 := sum_congr rfl fun q hq => by
              obtain ⟨y, _, _, hi⟩ := hq_Y1 q (hS0 q hq).1 (hS0 q hq).2.1 (hS0 q hq).2.2; rw [hi, card_singleton]
        _ = S0.card := by rw [sum_const, smul_eq_mul, mul_one]
    have hsubY : Y_u3 ∪ Y_pz ∪ Y_eb ∪ Y_b1 ∪ Y_b2 ⊆ Y :=
      union_subset (union_subset (union_subset (union_subset
        (biUnion_subset.mpr fun _ _ => inter_subset_right)
        (biUnion_subset.mpr fun _ _ => inter_subset_right))
        inter_subset_right)
        (by dsimp only [Y_b1]; split_ifs; exact inter_subset_right; exact empty_subset _))
        (by dsimp only [Y_b2]; split_ifs; exact inter_subset_right; exact empty_subset _)
    have hu3_ok : ∀ q ∈ AY_U3, q ∈ A ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty := fun q hq => ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
    have hpz_ok : ∀ q ∈ pzS, q ∈ A ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty := fun q hq => ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
    have htot6 : Y_u3.card + Y_pz.card + Y_eb.card + Y_b1.card + Y_b2.card ≤ 6 := by
      have hc := (card_le_card hsubY).trans_eq hYcard
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_A_B AY_U3 B2 hu3_ok, hdisj_A_B pzS B2 hpz_ok⟩, hdisj_eb_B B2⟩, hdisj_b1_b2⟩),
          card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_A_B AY_U3 B1 hu3_ok, hdisj_A_B pzS B1 hpz_ok⟩, hdisj_eb_B B1⟩),
          card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_A_eb AY_U3 hu3_ok, hdisj_A_eb pzS hpz_ok⟩),
          card_union_of_disjoint hdisj_u3_pz] at hc
      exact hc
    have huYW_le : uYW m1 m2 k.1 ≤ Y_b1.card + Y_b2.card := by
      have hB_Y : ∀ (Bi : ↑(Triples M)) (mi : Nat), x ∉ Bi.1 → (∀ u : Fin 5, bit mi u.1 = decide (ws u ∈ Bi.1)) →
          (if bit mi k.1 then 3 - pop5 mi else 0) ≤ (if ws k ∈ Bi.1 then (Bi.1 ∩ Y).card else 0) := fun Bi mi hxBi hmi => by
        rw [hmi k]; by_cases hm : ws k ∈ Bi.1
        · simp only [hm, decide_true, ↓reduceIte]
          have hsub : Bi.1 ⊆ (Bi.1 ∩ Y) ∪ (Bi.1 ∩ W) ∪ (if x ∈ Bi.1 then {x} else ∅) := fun v hv => by
            rcases mem_union.mp (hun_V ▸ mem_univ v) with h1 | hW'
            · rcases mem_insert.mp h1 with rfl | hY'
              · exact mem_union_right _ (by simp [hv])
              · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hv, hY'⟩))
            · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hv, hW'⟩))
          have hpop : pop5 mi = (Bi.1 ∩ W).card := by
            have hcW : (Bi.1 ∩ W).card = (W.filter fun w => w ∈ Bi.1).card := by congr 1; ext v; simp [mem_inter, mem_filter, and_comm]
            have h0 : bit mi 0 = decide (ws 0 ∈ Bi.1) := hmi 0
            have h1 : bit mi 1 = decide (ws 1 ∈ Bi.1) := hmi 1
            have h2 : bit mi 2 = decide (ws 2 ∈ Bi.1) := hmi 2
            have h3 : bit mi 3 = decide (ws 3 ∈ Bi.1) := hmi 3
            have h4 : bit mi 4 = decide (ws 4 ∈ Bi.1) := hmi 4
            rw [hcW, sa0_filter_W hws_inj hWeq]; unfold pop5; rw [h0, h1, h2, h3, h4]
          have h3 : 3 ≤ Bi.1.card := (mem_filter.mp Bi.2).2
          have hu := (card_le_card hsub).trans (card_union_le _ _)
          simp only [hxBi, ↓reduceIte, card_empty, add_zero] at hu
          have hu2 := hu.trans (card_union_le _ _)
          clear * - h3 hpop hu2; omega
        · simp [hm]
      dsimp only [uYW, Y_b1, Y_b2]
      have hxB1 : x ∉ B1.1 := fun hxB => disjoint_left.mp ((hA.1 _ hA1).2 B1 hB1c) hxB (by simp)
      have hxB2 : x ∉ B2.1 := fun hxB => disjoint_left.mp ((hA.1 _ hA2).2 B2 hB2c) hxB (by simp)
      have h1 := hB_Y B1 m1 hxB1 hm1_bit; have h2 := hB_Y B2 m2 hxB2 hm2_bit
      have hite1 : (if ws k ∈ B1.1 then B1.1 ∩ Y else ∅).card = if ws k ∈ B1.1 then (B1.1 ∩ Y).card else 0 := by split_ifs <;> simp
      have hite2 : (if ws k ∈ B2.1 then B2.1 ∩ Y else ∅).card = if ws k ∈ B2.1 then (B2.1 ∩ Y).card else 0 := by split_ifs <;> simp
      rw [hite1, hite2]; exact Nat.add_le_add h1 h2
    have hneed_le : needYv fu0 fu1 fu2 fu3 fu4 badE k.1 ≤ AY_U3.card := by
      let soloC (j : Fin 3) : Nat :=
        let nm := b2n (bit fu0 j.1) + b2n (bit fu1 j.1) * 2 + b2n (bit fu2 j.1) * 4 + b2n (bit fu3 j.1) * 8 + b2n (bit fu4 j.1) * 16
        if !bit nm k.1 then 0 else if
          (k.1 != 0 && bit nm 0 && !bit badE (edgeIdx k.1 0)) ||
          (k.1 != 1 && bit nm 1 && !bit badE (edgeIdx k.1 1)) ||
          (k.1 != 2 && bit nm 2 && !bit badE (edgeIdx k.1 2)) ||
          (k.1 != 3 && bit nm 3 && !bit badE (edgeIdx k.1 3)) ||
          (k.1 != 4 && bit nm 4 && !bit badE (edgeIdx k.1 4)) then 0 else 1
      have hsub_j : ∀ j : Fin 3, soloC j ≤ (AY_U3.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩).card := fun j => by
        dsimp only [soloC]
        cases h1 : bit (b2n (bit fu0 j.1) + b2n (bit fu1 j.1) * 2 + b2n (bit fu2 j.1) * 4 + b2n (bit fu3 j.1) * 8 + b2n (bit fu4 j.1) * 16) k.1
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          split_ifs with h2
          · exact Nat.zero_le _
          · obtain ⟨q, hqA, hqc, hwkq, hqY⟩ := hsolo_ex k j ⟨h1, Bool.eq_false_iff.mpr h2⟩
            refine Finset.one_le_card.mpr ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨hqA, ?_, hwkq, hqY⟩, hqc⟩⟩
            rw [hqc]; fin_cases j <;> simp
      have hgrp := sum_group_colors AY_U3 ({is 1, is 2, is 3} : Finset I) Prod.snd (fun _ => 1)
      simp only [sum_const, smul_eq_mul, mul_one] at hgrp
      have hlhs : AY_U3.filter (fun q => q.2 ∈ ({is 1, is 2, is 3} : Finset I)) = AY_U3 := filter_true_of_mem fun q hq => (mem_filter.mp hq).2.1
      rw [hlhs, sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
          sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))] at hgrp
      have h0 : soloC 0 ≤ (AY_U3.filter fun q => q.2 = is 1).card := hsub_j 0
      have h1 : soloC 1 ≤ (AY_U3.filter fun q => q.2 = is 2).card := hsub_j 1
      have h2 : soloC 2 ≤ (AY_U3.filter fun q => q.2 = is 3).card := hsub_j 2
      change soloC 0 + soloC 1 + soloC 2 ≤ AY_U3.card
      clear * - hgrp h0 h1 h2; omega
    have hYb1_eq : Y_b1.card = if bit m1 k.1 then (B1.1 ∩ Y).card else 0 := by
      dsimp only [Y_b1]; rw [hm1_bit k]; by_cases hm : ws k ∈ B1.1 <;> simp [hm]
    have hYb2_eq : Y_b2.card = if bit m2 k.1 then (B2.1 ∩ Y).card else 0 := by
      dsimp only [Y_b2]; rw [hm2_bit k]; by_cases hm : ws k ∈ B2.1 <;> simp [hm]
    rw [hcard_bi AY_U3 hu3_ok, hcard_bi pzS hpz_ok, hYb1_eq, hYb2_eq] at htot6
    change AY_U3.card + (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card +
      (nb (remaining M A) (ws k) ∩ Y).card + (if bit m1 k.1 then (B1.1 ∩ Y).card else 0) +
      (if bit m2 k.1 then (B2.1 ∩ Y).card else 0) ≤ 6 at htot6
    clear * - htot6 hneed_le; omega
  ·
    let Qj := A.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩ ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty
    let nm := b2n (bit fu0 j.1) + b2n (bit fu1 j.1) * 2 + b2n (bit fu2 j.1) * 4 + b2n (bit fu3 j.1) * 8 + b2n (bit fu4 j.1) * 16
    let soloV (k : Fin 5) : Nat :=
      if !bit nm k.1 then 0 else if
        (k.1 != 0 && bit nm 0 && !bit badE (edgeIdx k.1 0)) ||
        (k.1 != 1 && bit nm 1 && !bit badE (edgeIdx k.1 1)) ||
        (k.1 != 2 && bit nm 2 && !bit badE (edgeIdx k.1 2)) ||
        (k.1 != 3 && bit nm 3 && !bit badE (edgeIdx k.1 3)) ||
        (k.1 != 4 && bit nm 4 && !bit badE (edgeIdx k.1 4)) then 0 else 1
    have hsub_k : ∀ k : Fin 5, soloV k ≤ (Qj.filter fun q => ws k ∈ q.1).card := fun k => by
      dsimp only [soloV]
      cases h1 : bit nm k.1
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split_ifs with h2
        · exact Nat.zero_le _
        · obtain ⟨q, hqA, hqc, hwkq, hqY⟩ := hsolo_ex k j ⟨h1, Bool.eq_false_iff.mpr h2⟩
          have hwkW : ws k ∈ W := by rw [hWeq]; fin_cases k <;> simp
          exact Finset.one_le_card.mpr ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨hqA, hqc, ⟨ws k, mem_inter.mpr ⟨hwkq, hwkW⟩⟩, hqY⟩, hwkq⟩⟩
    have h1W : ∀ q ∈ Qj, (q.1 ∩ W).card = 1 := fun q hq => by
      obtain ⟨hqA, _, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hq
      obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp hw).1
      have hne : y ≠ w := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h ▸ (mem_inter.mp hw).2)
      have hyz : y = z := (show y = w ∨ y = z by simpa [hqe] using (mem_inter.mp hy).1).resolve_left hne
      rw [← hyz] at hqe
      have heq : q.1 ∩ W = {w} := by
        ext u; simp only [mem_inter, mem_singleton, hqe, mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun h => (disjoint_left.mp hdisj_YW (h ▸ (mem_inter.mp hy).2) h2).elim), fun h => ⟨Or.inl h, h ▸ (mem_inter.mp hw).2⟩⟩
      rw [heq, card_singleton]
    have hsumW : Qj.card = ∑ w ∈ W, (Qj.filter fun q => w ∈ q.1).card := by
      calc Qj.card = ∑ q ∈ Qj, (q.1 ∩ W).card := by rw [sum_congr rfl h1W, sum_const, smul_eq_mul, mul_one]
        _ = ∑ w ∈ W, (Qj.filter fun q => w ∈ q.1).card := sum_inter_incidence Qj Prod.fst W
    rw [sa0_sum_W hws_inj hWeq] at hsumW
    have h0 := hsub_k 0; have h1 := hsub_k 1; have h2 := hsub_k 2; have h3 := hsub_k 3; have h4 := hsub_k 4
    change soloV 0 + soloV 1 + soloV 2 + soloV 3 + soloV 4 ≤ Qj.card
    clear * - hsumW h0 h1 h2 h3 h4; omega
lemma subA0_rWMax2_and_spEx {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    (hA0 : (({x, ws 0} : B), is 0) ∈ A) (hA1 : (({x, ws 1} : B), is 1) ∈ A) (hA2 : (({x, ws 2} : B), is 2) ∈ A)
    {B1 B2 T0 : ↑(Triples M)} (hT0 : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    (hB1c : c B1 = is 1) (hB2c : c B2 = is 2)
    (hpdx : pd M x = 9)
    {m1 m2 badE csz2 : Nat}
    (hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    (hbadE_F0 : ∀ a b : Fin 5, a ≠ b →
      (∃ q ∈ A, q.2 ∉ used c A x ∧ q.1 = {ws a, ws b}) → bit badE (edgeIdx a.1 b.1) = false)
    {p0v p1v p2v p3v p4v r0v r1v r2v r3v r4v ac30 ac31 ac32 ac33 ac34 ma0 ma1 ma2 ma3 ma4 : Nat}
    {u0v u1v u2v u3v u4v : Nat}
    (hpz : ∀ k : Fin 5,
      (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card =
        match k.1 with | 0 => p0v | 1 => p1v | 2 => p2v | 3 => p3v | _ => p4v)
    (hr_le : ∀ k : Fin 5,
      (match k.1 with | 0 => r0v | 1 => r1v | 2 => r2v | 3 => r3v | _ => r4v) ≤ rdeg M A (ws k))
    (hac3_le : ∀ k : Fin 5,
      (match k.1 with | 0 => ac30 | 1 => ac31 | 2 => ac32 | 3 => ac33 | _ => ac34) ≤ ac A (ws k))
    (hma_ge : ∀ k : Fin 5,
      ac A (ws k) ≤ match k.1 with | 0 => ma0 | 1 => ma1 | 2 => ma2 | 3 => ma3 | _ => ma4)
    (hu_bit : ∀ k : Fin 5, ∀ j : Fin 3,
      bit (match k.1 with | 0 => u0v | 1 => u1v | 2 => u2v | 3 => u3v | _ => u4v) j.1 =
      decide (is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k)))
    (hcsz2_f : ∀ j : Fin 3, bit csz2 j.1 = false → csz c (is ⟨j.1 + 1, by omega⟩) = 1)
    {spY_lo exT rMinE : Nat}
    (hspY_lo : spY_lo ≤ ∑ y ∈ Y, pd M y)
    (hsp126 : (∑ v : V, pd M v) + 6 * (rMinE + 3 + exT) ≤ 126)
    {df0 df1 df2 acap0 acap1 acap2 : Nat}
    (hAYU_df : ∀ j : Fin 3,
      (match j.1 with | 0 => df0 | 1 => df1 | _ => df2) ≤
      (A.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩ ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card +
      2 * (A.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩ ∧ q.1 ⊆ Y).card)
    (hAWU_acap : ∀ j : Fin 3,
      (A.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩ ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤
      match j.1 with | 0 => acap0 | 1 => acap1 | _ => acap2)
    {remQ_act : Nat}
    (hAYU_tot :
      (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card +
      (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card +
      (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card ≤ remQ_act) :
    let fu0 := diff3 (diff3 u0v (buW m1 m2 0)) csz2
    let fu1 := diff3 (diff3 u1v (buW m1 m2 1)) csz2
    let fu2 := diff3 (diff3 u2v (buW m1 m2 2)) csz2
    let fu3 := diff3 (diff3 u3v (buW m1 m2 3)) csz2
    let fu4 := diff3 (diff3 u4v (buW m1 m2 4)) csz2
    let fc0 := and3 (diff3 u0v (buW m1 m2 0)) csz2
    let fc1 := and3 (diff3 u1v (buW m1 m2 1)) csz2
    let fc2 := and3 (diff3 u2v (buW m1 m2 2)) csz2
    let fc3 := and3 (diff3 u3v (buW m1 m2 3)) csz2
    let fc4 := and3 (diff3 u4v (buW m1 m2 4)) csz2
    let remA0 := ma0 - 1 - p0v - pop3 fu0
    let remA1 := ma1 - 1 - p1v - pop3 fu1
    let remA2 := ma2 - 1 - p2v - pop3 fu2
    let remA3 := ma3 - p3v - pop3 fu3
    let remA4 := ma4 - p4v - pop3 fu4
    let pAll0 := ac30 - (1 + p0v + pop3 fu0)
    let pAll1 := ac31 - (1 + p1v + pop3 fu1)
    let pAll2 := ac32 - (1 + p2v + pop3 fu2)
    let pAll3 := ac33 - (p3v + pop3 fu3)
    let pAll4 := ac34 - (p4v + pop3 fu4)
    let sumPaidAll := pAll0 + pAll1 + pAll2 + pAll3 + pAll4
    let sumPaidCsz2 := minN pAll0 (pop3 fc0) + minN pAll1 (pop3 fc1) + minN pAll2 (pop3 fc2) + minN pAll3 (pop3 fc3) + minN pAll4 (pop3 fc4)
    let acSl12 := (ma1 - 1 - p1v) + (ma2 - 1 - p2v)
    let rWMax := minN 6 (minN (freeW12 badE) acSl12)
    let freeW12_2 :=
      b2n (!bit badE 0 && Nat.blt 0 remA0 && Nat.blt 0 remA1) + b2n (!bit badE 1 && Nat.blt 0 remA0 && Nat.blt 0 remA2) +
      b2n (!bit badE 4 && Nat.blt 0 remA1 && Nat.blt 0 remA2) + b2n (!bit badE 5 && Nat.blt 0 remA1 && Nat.blt 0 remA3) +
      b2n (!bit badE 6 && Nat.blt 0 remA1 && Nat.blt 0 remA4) + b2n (!bit badE 7 && Nat.blt 0 remA2 && Nat.blt 0 remA3) +
      b2n (!bit badE 8 && Nat.blt 0 remA2 && Nat.blt 0 remA4)
    let spRaw := 9 + spY_lo + (r0v + ac30) + (r1v + ac31) + (r2v + ac32) + (r3v + ac33) + (r4v + ac34)
    let spBase := spRaw - sumPaidAll
    let rWMax2 := minN rWMax (minN freeW12_2 (minN (remA1 + remA2) ((126 - 6 * (rMinE + 3 + exT) - spBase) / 2)))
    let qc0 := if Nat.blt acap0 df0 then (df0 - acap0 + 1) / 2 else 0
    let qc1 := if Nat.blt acap1 df1 then (df1 - acap1 + 1) / 2 else 0
    let qc2 := if Nat.blt acap2 df2 then (df2 - acap2 + 1) / 2 else 0
    let defCsz2 := (if bit csz2 0 then df0 else 0) + (if bit csz2 1 then df1 else 0) + (if bit csz2 2 then df2 else 0)
    let qOther := (if !bit csz2 0 then qc0 else 0) + (if !bit csz2 1 then qc1 else 0) + (if !bit csz2 2 then qc2 else 0)
    (A.filter fun q => q.2 ∉ used c A x ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty).card ≤ rWMax2 ∧
    (∀ remQ, remQ_act ≤ remQ → spRaw + ((defCsz2 - 2 * (remQ - qOther)) - sumPaidCsz2) ≤ ∑ v : V, pd M v) := by
  intro fu0 fu1 fu2 fu3 fu4 fc0 fc1 fc2 fc3 fc4 remA0 remA1 remA2 remA3 remA4
    pAll0 pAll1 pAll2 pAll3 pAll4 sumPaidAll sumPaidCsz2 acSl12 rWMax freeW12_2
    spRaw spBase rWMax2 qc0 qc1 qc2 defCsz2 qOther
  have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
  let F4 := a1a0_F4 M c A x p0
  let U3 : Finset I := {is 1, is 2, is 3}
  let RW12 := A.filter fun q => q.2 ∉ used c A x ∧ q.1 ⊆ W ∧ (q.1 ∩ ({ws 1, ws 2} : B)).Nonempty
  let AWU_c := A.filter fun q => (∃ j : Fin 3, bit csz2 j.1 = true ∧ q.2 = is ⟨j.1 + 1, by omega⟩) ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty
  have hsp_split : ∑ v : V, pd M v = 9 + (∑ y ∈ Y, pd M y) +
      (pd M (ws 0) + pd M (ws 1) + pd M (ws 2) + pd M (ws 3) + pd M (ws 4)) := by
    have hdisj_x : Disjoint ({x} : B) Y := by simp [hxY]
    have hdisj_xYW : Disjoint (insert x Y) W := disjoint_insert_left.mpr ⟨hxW, hdisj_YW⟩
    have h1 : ∑ v : V, pd M v = (∑ v ∈ insert x Y, pd M v) + ∑ w ∈ W, pd M w := by
      rw [← sum_union hdisj_xYW, hun_V]
    rw [h1, sum_insert hxY, hpdx, sa0_sum_W hws_inj hWeq]
  have hfu_pop : ∀ k : Fin 5,
      let fuk := match k.1 with | 0 => fu0 | 1 => fu1 | 2 => fu2 | 3 => fu3 | _ => fu4
      let fck := match k.1 with | 0 => fc0 | 1 => fc1 | 2 => fc2 | 3 => fc3 | _ => fc4
      let bak := if k.1 < 3 then 1 else 0
      let pzk := match k.1 with | 0 => p0v | 1 => p1v | 2 => p2v | 3 => p3v | _ => p4v
      let ac3k := match k.1 with | 0 => ac30 | 1 => ac31 | 2 => ac32 | 3 => ac33 | _ => ac34
      let pAllk := ac3k - (bak + pzk + pop3 fuk)
      bak + pzk + pop3 fuk + (RW12.filter fun q => ws k ∈ q.1).card ≤ ac A (ws k) ∧
      (AWU_c.filter fun q => ws k ∈ q.1).card ≤ pop3 fck ∧
      bak + pzk + pop3 fuk + (AWU_c.filter fun q => ws k ∈ q.1).card ≤ ac A (ws k) := fun k => by
    intro fuk fck bak pzk ac3k pAllk
    have hwkW : ws k ∈ W := by rw [hWeq]; fin_cases k <;> simp
    have hwkx : ws k ≠ x := fun h => hxW (h ▸ hwkW)
    have hwk_notY : ws k ∉ Y := fun h => disjoint_left.mp hdisj_YW h hwkW
    let uk := match k.1 with | 0 => u0v | 1 => u1v | 2 => u2v | 3 => u3v | _ => u4v
    let buk := buW m1 m2 k.1
    have hdiff_b : ∀ a b : Nat, ∀ j : Fin 3, bit (diff3 a b) j.1 = (bit a j.1 && !bit b j.1) := fun a b j => by
      have hb := sa0_bit_mk3 (bit a 0 && !bit b 0) (bit a 1 && !bit b 1) (bit a 2 && !bit b 2)
      unfold diff3; fin_cases j; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2
    have hand_b : ∀ a b : Nat, ∀ j : Fin 3, bit (and3 a b) j.1 = (bit a j.1 && bit b j.1) := fun a b j => by
      have hb := sa0_bit_mk3 (bit a 0 && bit b 0) (bit a 1 && bit b 1) (bit a 2 && bit b 2)
      unfold and3; fin_cases j; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2
    have hfuk_eq : fuk = diff3 (diff3 uk buk) csz2 := by fin_cases k <;> rfl
    have hfck_eq : fck = and3 (diff3 uk buk) csz2 := by fin_cases k <;> rfl
    have hfu_j : ∀ j : Fin 3, bit fuk j.1 = true →
        ∃ q ∈ A, q.2 = is ⟨j.1 + 1, by omega⟩ ∧ ws k ∈ q.1 ∧ x ∉ q.1 := fun j hj => by
      rw [hfuk_eq, hdiff_b, hdiff_b] at hj
      simp only [Bool.and_eq_true] at hj
      obtain ⟨⟨huj, hnotbu⟩, hnotc⟩ := hj
      have hused : is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k) := of_decide_eq_true ((hu_bit k j).symm.trans huj)
      have hcsz1 : csz c (is ⟨j.1 + 1, by omega⟩) = 1 := hcsz2_f j (by simpa using hnotc)
      have hnotT : is ⟨j.1 + 1, by omega⟩ ∉ tc c (ws k) := fun ht => by
        obtain ⟨T, hwkT, hTc⟩ := mem_tc.mp ht
        have hbase : T = match j.1 with | 0 => B1 | 1 => B2 | _ => T0 := by
          obtain ⟨Z, hZ⟩ := card_eq_one.mp hcsz1
          have hTm : T ∈ cblk c (is ⟨j.1 + 1, by omega⟩) := mem_filter.mpr ⟨mem_attach _ _, hTc⟩
          have hBm : (match j.1 with | 0 => B1 | 1 => B2 | _ => T0) ∈ cblk c (is ⟨j.1 + 1, by omega⟩) := by
            refine mem_filter.mpr ⟨mem_attach _ _, ?_⟩; fin_cases j; exact hB1c; exact hB2c; exact hT0c
          exact (mem_singleton.mp (hZ ▸ hTm)).trans (mem_singleton.mp (hZ ▸ hBm)).symm
        have hbu_t : bit buk j.1 = true := by
          have hbb : (bit (buW m1 m2 k.1) 0 = true ↔ k.1 = 1 ∨ bit m1 k.1 = true) ∧
              (bit (buW m1 m2 k.1) 1 = true ↔ k.1 = 2 ∨ bit m2 k.1 = true) ∧
              (bit (buW m1 m2 k.1) 2 = true ↔ k.1 = 3 ∨ k.1 = 4) := by
            unfold buW; fin_cases k <;> cases bit m1 _ <;> cases bit m2 _ <;> decide
          fin_cases j
          · have hwkB : ws k ∈ B1.1 := by rw [hbase] at hwkT; exact hwkT
            exact hbb.1.mpr (Or.inr ((hm1_bit k).trans (decide_eq_true hwkB)))
          · have hwkB : ws k ∈ B2.1 := by rw [hbase] at hwkT; exact hwkT
            exact hbb.2.1.mpr (Or.inr ((hm2_bit k).trans (decide_eq_true hwkB)))
          · have hwkT0 : ws k ∈ T0.1 := by rw [hbase] at hwkT; exact hwkT
            rw [hT0] at hwkT0
            rcases (show ws k = x ∨ ws k = ws 3 ∨ ws k = ws 4 by simpa using hwkT0) with h' | h' | h'
            · exact (hwkx h').elim
            · exact hbb.2.2.mpr (Or.inl (congrArg Fin.val (hws_inj h')))
            · exact hbb.2.2.mpr (Or.inr (congrArg Fin.val (hws_inj h')))
        rw [hbu_t] at hnotbu; simp at hnotbu
      obtain ⟨q, hqA, hwkq, hqc⟩ := mem_pc.mp ((mem_union.mp hused).resolve_left hnotT)
      have hxq : x ∉ q.1 := fun hxin => by
        obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
        have hxe : q.1 = {x, ws k} := by
          rw [hqe, (show x = ws k ∨ x = z by simpa [hqe] using hxin).resolve_left hwkx.symm, Finset.pair_comm]
        have hqeq : q = ({x, ws k}, is ⟨j.1 + 1, by omega⟩) := Prod.ext hxe hqc
        have hbu_t : bit buk j.1 = true := by
          have hbb : (bit (buW m1 m2 k.1) 0 = true ↔ k.1 = 1 ∨ bit m1 k.1 = true) ∧
              (bit (buW m1 m2 k.1) 1 = true ↔ k.1 = 2 ∨ bit m2 k.1 = true) ∧
              (bit (buW m1 m2 k.1) 2 = true ↔ k.1 = 3 ∨ k.1 = 4) := by
            unfold buW; fin_cases k <;> cases bit m1 _ <;> cases bit m2 _ <;> decide
          fin_cases j
          · have hk1 : k = 1 := by
              by_contra hne
              have hqne : q ≠ ({x, ws 1}, is 1) := fun he => hne (hws_inj (by
                have hf : ({x, ws k} : B) = {x, ws 1} := hxe.symm.trans (congrArg Prod.fst he)
                have hm : ws k ∈ ({x, ws 1} : B) := by rw [← hf]; simp
                exact (show ws k = x ∨ ws k = ws 1 by simpa using hm).resolve_left hwkx))
              exact disjoint_left.mp ((hA.2 q hqA _ hA1 hqne).2 hqc) hxin (by simp)
            exact hbb.1.mpr (Or.inl (by rw [hk1]; rfl))
          · have hk2 : k = 2 := by
              by_contra hne
              have hqne : q ≠ ({x, ws 2}, is 2) := fun he => hne (hws_inj (by
                have hf : ({x, ws k} : B) = {x, ws 2} := hxe.symm.trans (congrArg Prod.fst he)
                have hm : ws k ∈ ({x, ws 2} : B) := by rw [← hf]; simp
                exact (show ws k = x ∨ ws k = ws 2 by simpa using hm).resolve_left hwkx))
              exact disjoint_left.mp ((hA.2 q hqA _ hA2 hqne).2 hqc) hxin (by simp)
            exact hbb.2.1.mpr (Or.inl (by rw [hk2]; rfl))
          · exfalso; exact disjoint_left.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) (by rw [hT0]; simp) hxin
        rw [hbu_t] at hnotbu; simp at hnotbu
      exact ⟨q, hqA, hqc, hwkq, hxq⟩
    let AXk := A.filter fun q => x ∈ q.1 ∧ ws k ∈ q.1
    let pzSk := A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
    let AFuk := A.filter fun q => (∃ j : Fin 3, bit fuk j.1 = true ∧ q.2 = is ⟨j.1 + 1, by omega⟩) ∧ ws k ∈ q.1 ∧ x ∉ q.1
    have hAX_card : bak ≤ AXk.card := by
      dsimp only [bak]
      by_cases hk3 : k.1 < 3
      · rw [if_pos hk3]
        fin_cases k
        · exact Finset.one_le_card.mpr ⟨({x, ws 0}, is 0), mem_filter.mpr ⟨hA0, by simp, by simp⟩⟩
        · exact Finset.one_le_card.mpr ⟨({x, ws 1}, is 1), mem_filter.mpr ⟨hA1, by simp, by simp⟩⟩
        · exact Finset.one_le_card.mpr ⟨({x, ws 2}, is 2), mem_filter.mpr ⟨hA2, by simp, by simp⟩⟩
        · simp at hk3
        · simp at hk3
      · rw [if_neg hk3]; exact Nat.zero_le _
    have hpz_card : pzSk.card = pzk := hpz k
    have hAFu_card : pop3 fuk ≤ AFuk.card := by
      have hp3 : pop3 fuk = b2n (bit fuk 0) + b2n (bit fuk 1) + b2n (bit fuk 2) :=
        pop3_eq fuk (by rw [hfuk_eq]; exact (sa0_bit_mk3 _ _ _).1)
      have hgrp := sum_group_colors AFuk U3 Prod.snd (fun _ => 1)
      simp only [sum_const, smul_eq_mul, mul_one] at hgrp
      have hlhs : AFuk.filter (fun q => q.2 ∈ U3) = AFuk := filter_true_of_mem fun q hq => by
        obtain ⟨j, _, hqc⟩ := (mem_filter.mp hq).2.1; rw [hqc]; fin_cases j <;> simp [U3]
      rw [hlhs, sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
          sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))] at hgrp
      have hge_j : ∀ j : Fin 3, b2n (bit fuk j.1) ≤ (AFuk.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩).card := fun j => by
        cases hb : bit fuk j.1
        · simp [b2n]
        · simp only [b2n, ↓reduceIte]
          obtain ⟨q, hqA, hqc, hwkq, hxq⟩ := hfu_j j hb
          exact Finset.one_le_card.mpr ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨hqA, ⟨j, hb, hqc⟩, hwkq, hxq⟩, hqc⟩⟩
      have h0 : b2n (bit fuk 0) ≤ (AFuk.filter fun q => q.2 = is 1).card := hge_j 0
      have h1 : b2n (bit fuk 1) ≤ (AFuk.filter fun q => q.2 = is 2).card := hge_j 1
      have h2 : b2n (bit fuk 2) ≤ (AFuk.filter fun q => q.2 = is 3).card := hge_j 2
      rw [hp3]; clear * - hgrp h0 h1 h2; omega
    have hd_AX_pz : Disjoint AXk pzSk := disjoint_left.mpr fun q h1 h2 => by
      obtain ⟨hqA, hxq, hwkq⟩ := mem_filter.mp h1; obtain ⟨_, _, _, ⟨y, hy⟩⟩ := mem_filter.mp h2
      obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
      have hxe : q.1 = {ws k, x} := by rw [hqe, (show x = ws k ∨ x = z by simpa [hqe] using hxq).resolve_left hwkx.symm]
      rcases (show y = ws k ∨ y = x by simpa [hxe] using (mem_inter.mp hy).1) with rfl | rfl
      · exact hwk_notY (mem_inter.mp hy).2
      · exact hxY (mem_inter.mp hy).2
    have hd_AX_fu : Disjoint AXk AFuk := disjoint_left.mpr fun q h1 h2 => (mem_filter.mp h2).2.2.2 (mem_filter.mp h1).2.1
    have hd_pz_fu : Disjoint pzSk AFuk := disjoint_left.mpr fun q h1 h2 => by
      obtain ⟨j, _, hqc⟩ := (mem_filter.mp h2).2.1
      exact disjoint_left.mp hFU.1 (mem_filter.mp h1).2.1 (by rw [hqc]; fin_cases j <;> simp)
    have hsub3 : AXk ∪ pzSk ∪ AFuk ⊆ ai A (ws k) :=
      union_subset (union_subset (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩)
        (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩))
        (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩)
    have hRW_disj : Disjoint (AXk ∪ pzSk ∪ AFuk) (RW12.filter fun q => ws k ∈ q.1) := by
      refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact disjoint_left.mpr fun q h1 h2 => hxW ((mem_filter.mp (mem_filter.mp h2).1).2.2.1 (mem_filter.mp h1).2.1)
      · exact disjoint_left.mpr fun q h1 h2 => by
          obtain ⟨y, hy⟩ := (mem_filter.mp h1).2.2.2
          exact disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 ((mem_filter.mp (mem_filter.mp h2).1).2.2.1 (mem_inter.mp hy).1)
      · exact disjoint_left.mpr fun q h1 h2 => by
          obtain ⟨j, _, hqc⟩ := (mem_filter.mp h1).2.1
          exact (mem_filter.mp (mem_filter.mp h2).1).2.1 (by rw [hqc, hux]; fin_cases j <;> simp)
    have hRW_sub : (AXk ∪ pzSk ∪ AFuk) ∪ (RW12.filter fun q => ws k ∈ q.1) ⊆ ai A (ws k) :=
      union_subset hsub3 (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
    have hRW_bd : bak + pzk + pop3 fuk + (RW12.filter fun q => ws k ∈ q.1).card ≤ ac A (ws k) := by
      have hc' : AXk.card + pzSk.card + AFuk.card + (RW12.filter fun q => ws k ∈ q.1).card ≤ ac A (ws k) := by
        have h' := card_le_card hRW_sub
        rw [card_union_of_disjoint hRW_disj, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_AX_fu, hd_pz_fu⟩),
            card_union_of_disjoint hd_AX_pz] at h'
        exact h'
      rw [hpz_card] at hc'
      clear * - hc' hAX_card hAFu_card; omega
    have hAWUc_fc : ∀ q ∈ AWU_c.filter fun q => ws k ∈ q.1,
        ∃ j : Fin 3, bit fck j.1 = true ∧ q.2 = is ⟨j.1 + 1, by omega⟩ := fun q hq => by
      obtain ⟨hqW, hwkq⟩ := mem_filter.mp hq
      obtain ⟨hqA, ⟨j, hcj, hqc⟩, _, ⟨y, hy⟩⟩ := mem_filter.mp hqW
      have hused : is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k) := mem_union_right _ (mem_pc.mpr ⟨q, hqA, hwkq, hqc⟩)
      have hxq : x ∉ q.1 := fun hxin => by
        obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
        have hxe : q.1 = {ws k, x} := by rw [hqe, (show x = ws k ∨ x = z by simpa [hqe] using hxin).resolve_left hwkx.symm]
        rcases (show y = ws k ∨ y = x by simpa [hxe] using (mem_inter.mp hy).1) with rfl | rfl
        · exact hwk_notY (mem_inter.mp hy).2
        · exact hxY (mem_inter.mp hy).2
      have hbu_f : bit buk j.1 = false := by
        have hbu_bits := sa0_buW_bits m1 m2 k.1 k.isLt
        by_contra hb; have hbt := Bool.eq_true_of_not_eq_false hb
        fin_cases j
        · rcases hbu_bits.2.1 hbt with hk1 | hm1
          · have hk1' : k = 1 := Fin.ext hk1; subst hk1'
            have hqne : q ≠ ({x, ws 1}, is 1) := fun he => hxq (by rw [congrArg Prod.fst he]; simp)
            exact disjoint_left.mp ((hA.2 q hqA _ hA1 hqne).2 hqc) hwkq (by simp)
          · exact disjoint_left.mp ((hA.1 q hqA).2 B1 (hB1c.trans hqc.symm)) (of_decide_eq_true ((hm1_bit k).symm.trans hm1)) hwkq
        · rcases hbu_bits.2.2.1 hbt with hk2 | hm2
          · have hk2' : k = 2 := Fin.ext hk2; subst hk2'
            have hqne : q ≠ ({x, ws 2}, is 2) := fun he => hxq (by rw [congrArg Prod.fst he]; simp)
            exact disjoint_left.mp ((hA.2 q hqA _ hA2 hqne).2 hqc) hwkq (by simp)
          · exact disjoint_left.mp ((hA.1 q hqA).2 B2 (hB2c.trans hqc.symm)) (of_decide_eq_true ((hm2_bit k).symm.trans hm2)) hwkq
        · rcases hbu_bits.2.2.2 hbt with hk3 | hk4
          · have hk3' : k = 3 := Fin.ext hk3; subst hk3'
            exact disjoint_left.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) (by rw [hT0]; simp) hwkq
          · have hk4' : k = 4 := Fin.ext hk4; subst hk4'
            exact disjoint_left.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) (by rw [hT0]; simp) hwkq
      refine ⟨j, ?_, hqc⟩
      rw [hfck_eq, hand_b, hdiff_b, hu_bit k j, decide_eq_true hused, hbu_f, hcj]; rfl
    have hAWUc_le_fc : (AWU_c.filter fun q => ws k ∈ q.1).card ≤ pop3 fck := by
      let S := AWU_c.filter fun q => ws k ∈ q.1
      have hgrp := sum_group_colors S U3 Prod.snd (fun _ => 1)
      simp only [sum_const, smul_eq_mul, mul_one] at hgrp
      have hlhs : S.filter (fun q => q.2 ∈ U3) = S := filter_true_of_mem fun q hq => by
        obtain ⟨j, _, hqc⟩ := hAWUc_fc q hq; rw [hqc]; fin_cases j <;> simp [U3]
      rw [hlhs, sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
          sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))] at hgrp
      have hle_j : ∀ j : Fin 3, (S.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩).card ≤ b2n (bit fck j.1) := fun j => by
        by_cases he : (S.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩).card = 0
        · rw [he]; exact Nat.zero_le _
        · obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
          have hqS := (mem_filter.mp hq).1; have hqc := (mem_filter.mp hq).2
          obtain ⟨j', hfc', hqc'⟩ := hAWUc_fc q hqS
          have hjj' : j' = j := Fin.ext (by have := his_inj (hqc'.symm.trans hqc); simpa using congrArg Fin.val this)
          subst hjj'
          have hle1 : (S.filter fun q' => q'.2 = is ⟨j'.1 + 1, by omega⟩).card ≤ 1 := by
            have hsub : (S.filter fun q' => q'.2 = is ⟨j'.1 + 1, by omega⟩) ⊆ {q} := fun q' hq' => by
              rw [mem_singleton]; by_contra hne
              exact disjoint_left.mp ((hA.2 q' (mem_filter.mp (mem_filter.mp (mem_filter.mp hq').1).1).1
                q (mem_filter.mp (mem_filter.mp hqS).1).1 hne).2 ((mem_filter.mp hq').2.trans hqc.symm))
                (mem_filter.mp (mem_filter.mp hq').1).2 (mem_filter.mp hqS).2
            exact (card_le_card hsub).trans (by simp)
          rw [hfc']; simpa [b2n] using hle1
      have h0 : (S.filter fun q => q.2 = is 1).card ≤ b2n (bit fck 0) := hle_j 0
      have h1 : (S.filter fun q => q.2 = is 2).card ≤ b2n (bit fck 1) := hle_j 1
      have h2 : (S.filter fun q => q.2 = is 3).card ≤ b2n (bit fck 2) := hle_j 2
      have hp3 : pop3 fck = b2n (bit fck 0) + b2n (bit fck 1) + b2n (bit fck 2) :=
        pop3_eq fck (by rw [hfck_eq]; exact (sa0_bit_mk3 _ _ _).1)
      change S.card ≤ pop3 fck
      rw [hp3]; clear * - hgrp h0 h1 h2; omega
    have hAWUc_disj : Disjoint (AXk ∪ pzSk ∪ AFuk) (AWU_c.filter fun q => ws k ∈ q.1) := by
      refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact disjoint_left.mpr fun q h1 h2 => by
          obtain ⟨hqA, hxq, hwkq⟩ := mem_filter.mp h1
          obtain ⟨hqW, _⟩ := mem_filter.mp h2
          obtain ⟨_, _, _, ⟨y, hy⟩⟩ := mem_filter.mp hqW
          obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
          have hxe : q.1 = {ws k, x} := by rw [hqe, (show x = ws k ∨ x = z by simpa [hqe] using hxq).resolve_left hwkx.symm]
          rcases (show y = ws k ∨ y = x by simpa [hxe] using (mem_inter.mp hy).1) with rfl | rfl
          · exact hwk_notY (mem_inter.mp hy).2
          · exact hxY (mem_inter.mp hy).2
      · exact disjoint_left.mpr fun q h1 h2 => by
          obtain ⟨j, _, hqc⟩ := hAWUc_fc q h2
          exact disjoint_left.mp hFU.1 (mem_filter.mp h1).2.1 (by rw [hqc]; fin_cases j <;> simp)
      · exact disjoint_left.mpr fun q h1 h2 => by
          obtain ⟨j1, hf1, hqc1⟩ := (mem_filter.mp h1).2.1
          obtain ⟨j2, hf2, hqc2⟩ := (mem_filter.mp (mem_filter.mp h2).1).2.1
          have hjj : j1 = j2 := Fin.ext (by have := his_inj (hqc1.symm.trans hqc2); simpa using congrArg Fin.val this)
          subst hjj
          rw [hfuk_eq, hdiff_b, hf2] at hf1; simp at hf1
    have hAWUc_sub : (AXk ∪ pzSk ∪ AFuk) ∪ (AWU_c.filter fun q => ws k ∈ q.1) ⊆ ai A (ws k) :=
      union_subset hsub3 (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
    have hAWUc_bd : bak + pzk + pop3 fuk + (AWU_c.filter fun q => ws k ∈ q.1).card ≤ ac A (ws k) := by
      have hc' : AXk.card + pzSk.card + AFuk.card + (AWU_c.filter fun q => ws k ∈ q.1).card ≤ ac A (ws k) := by
        have h' := card_le_card hAWUc_sub
        rw [card_union_of_disjoint hAWUc_disj, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_AX_fu, hd_pz_fu⟩),
            card_union_of_disjoint hd_AX_pz] at h'
        exact h'
      rw [hpz_card] at hc'
      clear * - hc' hAX_card hAFu_card; omega
    exact ⟨hRW_bd, hAWUc_le_fc, hAWUc_bd⟩
  have hRW_at_k : ∀ k : Fin 5, (RW12.filter fun q => ws k ∈ q.1).card ≤
      match k.1 with | 0 => remA0 | 1 => remA1 | 2 => remA2 | 3 => remA3 | _ => remA4 := fun k => by
    have h1 := (hfu_pop k).1; have h2 := hma_ge k
    fin_cases k
    · change 1 + p0v + pop3 fu0 + (RW12.filter fun q => ws 0 ∈ q.1).card ≤ ac A (ws 0) at h1; change ac A (ws 0) ≤ ma0 at h2; change (RW12.filter fun q => ws 0 ∈ q.1).card ≤ remA0; dsimp only [remA0]; clear * - h1 h2; omega
    · change 1 + p1v + pop3 fu1 + (RW12.filter fun q => ws 1 ∈ q.1).card ≤ ac A (ws 1) at h1; change ac A (ws 1) ≤ ma1 at h2; change (RW12.filter fun q => ws 1 ∈ q.1).card ≤ remA1; dsimp only [remA1]; clear * - h1 h2; omega
    · change 1 + p2v + pop3 fu2 + (RW12.filter fun q => ws 2 ∈ q.1).card ≤ ac A (ws 2) at h1; change ac A (ws 2) ≤ ma2 at h2; change (RW12.filter fun q => ws 2 ∈ q.1).card ≤ remA2; dsimp only [remA2]; clear * - h1 h2; omega
    · change 0 + p3v + pop3 fu3 + (RW12.filter fun q => ws 3 ∈ q.1).card ≤ ac A (ws 3) at h1; change ac A (ws 3) ≤ ma3 at h2; change (RW12.filter fun q => ws 3 ∈ q.1).card ≤ remA3; dsimp only [remA3]; clear * - h1 h2; omega
    · change 0 + p4v + pop3 fu4 + (RW12.filter fun q => ws 4 ∈ q.1).card ≤ ac A (ws 4) at h1; change ac A (ws 4) ≤ ma4 at h2; change (RW12.filter fun q => ws 4 ∈ q.1).card ≤ remA4; dsimp only [remA4]; clear * - h1 h2; omega
  have hRW_sub12 : RW12.card ≤ (RW12.filter fun q => ws 1 ∈ q.1).card + (RW12.filter fun q => ws 2 ∈ q.1).card := by
    have hu : RW12 ⊆ (RW12.filter fun q => ws 1 ∈ q.1) ∪ (RW12.filter fun q => ws 2 ∈ q.1) := fun q hq => by
      obtain ⟨v, hv⟩ := (mem_filter.mp hq).2.2.2
      rcases (show v = ws 1 ∨ v = ws 2 by simpa using (mem_inter.mp hv).2) with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hq, (mem_inter.mp hv).1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, (mem_inter.mp hv).1⟩)
    exact (card_le_card hu).trans (card_union_le _ _)
  have hRW_rem12 : RW12.card ≤ remA1 + remA2 := by
    have h1 : (RW12.filter fun q => ws 1 ∈ q.1).card ≤ remA1 := hRW_at_k 1
    have h2 : (RW12.filter fun q => ws 2 ∈ q.1).card ≤ remA2 := hRW_at_k 2
    clear * - hRW_sub12 h1 h2; omega
  have hRW_acSl12 : RW12.card ≤ acSl12 := by
    dsimp only [acSl12, remA1, remA2] at hRW_rem12 ⊢; clear * - hRW_rem12; omega
  have hRW_6 : RW12.card ≤ 6 := by
    obtain ⟨f1, f2, f3, hf12, hf13, hf23, hF0_eq⟩ := sa0_F0_card3 his_inj hux
    have hsub_w : ∀ k : Fin 5, (RW12.filter fun q => ws k ∈ q.1).card ≤ 3 := fun k => by
      have hinj : Set.InjOn Prod.snd ((RW12.filter fun q => ws k ∈ q.1) : Set Entry) := fun q1 h1 q2 h2 heq => by
        by_contra hne
        exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp (mem_filter.mp h1).1).1 q2 (mem_filter.mp (mem_filter.mp h2).1).1 hne).2 heq)
          (mem_filter.mp h1).2 (mem_filter.mp h2).2
      rw [← card_image_of_injOn hinj]
      have him : (RW12.filter fun q => ws k ∈ q.1).image Prod.snd ⊆ (univ : Finset I) \ used c A x := fun col hc' => by
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hc'
        exact mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hq).1).2.1⟩
      have hc3 : ((univ : Finset I) \ used c A x).card = 3 := by
        rw [hF0_eq, card_insert_of_notMem (by simp [hf12, hf13]), card_pair hf23]
      exact (card_le_card him).trans_eq hc3
    have h1 := hsub_w 1; have h2 := hsub_w 2; clear * - hRW_sub12 h1 h2; omega
  have hRW_pair : ∀ q ∈ RW12,
      q.1 = {ws 0, ws 1} ∨ q.1 = {ws 0, ws 2} ∨ q.1 = {ws 1, ws 2} ∨
      q.1 = {ws 1, ws 3} ∨ q.1 = {ws 1, ws 4} ∨ q.1 = {ws 2, ws 3} ∨ q.1 = {ws 2, ws 4} := fun q hq => by
    obtain ⟨hqA, _, hqW, ⟨v, hv⟩⟩ := mem_filter.mp hq
    obtain ⟨u, huv, hqe⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp hv).1
    have huW : u ∈ W := hqW (hqe ▸ by simp)
    rw [hWeq] at huW
    rcases (show v = ws 1 ∨ v = ws 2 by simpa using (mem_inter.mp hv).2) with rfl | rfl
    · rcases (show u = ws 0 ∨ u = ws 1 ∨ u = ws 2 ∨ u = ws 3 ∨ u = ws 4 by simpa using huW) with rfl | rfl | rfl | rfl | rfl
      · left; rw [hqe, Finset.pair_comm]
      · exact (huv rfl).elim
      · right; right; left; exact hqe
      · right; right; right; left; exact hqe
      · right; right; right; right; left; exact hqe
    · rcases (show u = ws 0 ∨ u = ws 1 ∨ u = ws 2 ∨ u = ws 3 ∨ u = ws 4 by simpa using huW) with rfl | rfl | rfl | rfl | rfl
      · right; left; rw [hqe, Finset.pair_comm]
      · right; right; left; rw [hqe, Finset.pair_comm]
      · exact (huv rfl).elim
      · right; right; right; right; right; left; exact hqe
      · right; right; right; right; right; right; exact hqe
  have hRW_edge_le : ∀ (a b : Fin 5) (hab : a ≠ b) (ra rb : Nat),
      (RW12.filter fun q => ws a ∈ q.1).card ≤ ra → (RW12.filter fun q => ws b ∈ q.1).card ≤ rb →
      (RW12.filter fun q => q.1 = {ws a, ws b}).card ≤ b2n (!bit badE (edgeIdx a.1 b.1) && Nat.blt 0 ra && Nat.blt 0 rb) := fun a b hab ra rb hra hrb => by
    by_cases he : (RW12.filter fun q => q.1 = {ws a, ws b}).card = 0
    · rw [he]; exact Nat.zero_le _
    · obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
      have hqR := (mem_filter.mp hq).1; have hqe := (mem_filter.mp hq).2
      have hle1 : (RW12.filter fun q' => q'.1 = {ws a, ws b}).card ≤ 1 := by
        have hsub : (RW12.filter fun q' => q'.1 = {ws a, ws b}) ⊆ {q} := fun q' hq' => by
          rw [mem_singleton]; by_contra hne
          exact (hA.2 q' (mem_filter.mp (mem_filter.mp hq').1).1 q (mem_filter.mp hqR).1 hne).1 ((mem_filter.mp hq').2.trans hqe.symm)
        exact (card_le_card hsub).trans (by simp)
      have hbad : bit badE (edgeIdx a.1 b.1) = false :=
        hbadE_F0 a b hab ⟨q, (mem_filter.mp hqR).1, (mem_filter.mp hqR).2.1, hqe⟩
      have hpa : 0 < ra := lt_of_lt_of_le (card_pos.mpr ⟨q, mem_filter.mpr ⟨hqR, by rw [hqe]; simp⟩⟩) hra
      have hpb : 0 < rb := lt_of_lt_of_le (card_pos.mpr ⟨q, mem_filter.mpr ⟨hqR, by rw [hqe]; simp⟩⟩) hrb
      have hba : Nat.blt 0 ra = true := Nat.blt_eq.mpr hpa
      have hbb : Nat.blt 0 rb = true := Nat.blt_eq.mpr hpb
      rw [hbad, hba, hbb]; exact hle1
  have hRW_sum7 : RW12.card ≤
      (RW12.filter fun q => q.1 = {ws 0, ws 1}).card + (RW12.filter fun q => q.1 = {ws 0, ws 2}).card +
      (RW12.filter fun q => q.1 = {ws 1, ws 2}).card + (RW12.filter fun q => q.1 = {ws 1, ws 3}).card +
      (RW12.filter fun q => q.1 = {ws 1, ws 4}).card + (RW12.filter fun q => q.1 = {ws 2, ws 3}).card +
      (RW12.filter fun q => q.1 = {ws 2, ws 4}).card := by
    have hsub : RW12 ⊆
        (RW12.filter fun q => q.1 = {ws 0, ws 1}) ∪ (RW12.filter fun q => q.1 = {ws 0, ws 2}) ∪
        (RW12.filter fun q => q.1 = {ws 1, ws 2}) ∪ (RW12.filter fun q => q.1 = {ws 1, ws 3}) ∪
        (RW12.filter fun q => q.1 = {ws 1, ws 4}) ∪ (RW12.filter fun q => q.1 = {ws 2, ws 3}) ∪
        (RW12.filter fun q => q.1 = {ws 2, ws 4}) := fun q hq => by
      rcases hRW_pair q hq with h | h | h | h | h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq, h⟩))))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, h⟩))))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, h⟩)))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, h⟩))))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, h⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, h⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _)) _))
  have hRW_free2 : RW12.card ≤ freeW12_2 := by
    have e0 : (RW12.filter fun q => q.1 = {ws 0, ws 1}).card ≤ b2n (!bit badE 0 && Nat.blt 0 remA0 && Nat.blt 0 remA1) :=
      hRW_edge_le 0 1 (by decide) remA0 remA1 (hRW_at_k 0) (hRW_at_k 1)
    have e1 : (RW12.filter fun q => q.1 = {ws 0, ws 2}).card ≤ b2n (!bit badE 1 && Nat.blt 0 remA0 && Nat.blt 0 remA2) :=
      hRW_edge_le 0 2 (by decide) remA0 remA2 (hRW_at_k 0) (hRW_at_k 2)
    have e4 : (RW12.filter fun q => q.1 = {ws 1, ws 2}).card ≤ b2n (!bit badE 4 && Nat.blt 0 remA1 && Nat.blt 0 remA2) :=
      hRW_edge_le 1 2 (by decide) remA1 remA2 (hRW_at_k 1) (hRW_at_k 2)
    have e5 : (RW12.filter fun q => q.1 = {ws 1, ws 3}).card ≤ b2n (!bit badE 5 && Nat.blt 0 remA1 && Nat.blt 0 remA3) :=
      hRW_edge_le 1 3 (by decide) remA1 remA3 (hRW_at_k 1) (hRW_at_k 3)
    have e6 : (RW12.filter fun q => q.1 = {ws 1, ws 4}).card ≤ b2n (!bit badE 6 && Nat.blt 0 remA1 && Nat.blt 0 remA4) :=
      hRW_edge_le 1 4 (by decide) remA1 remA4 (hRW_at_k 1) (hRW_at_k 4)
    have e7 : (RW12.filter fun q => q.1 = {ws 2, ws 3}).card ≤ b2n (!bit badE 7 && Nat.blt 0 remA2 && Nat.blt 0 remA3) :=
      hRW_edge_le 2 3 (by decide) remA2 remA3 (hRW_at_k 2) (hRW_at_k 3)
    have e8 : (RW12.filter fun q => q.1 = {ws 2, ws 4}).card ≤ b2n (!bit badE 8 && Nat.blt 0 remA2 && Nat.blt 0 remA4) :=
      hRW_edge_le 2 4 (by decide) remA2 remA4 (hRW_at_k 2) (hRW_at_k 4)
    dsimp only [freeW12_2]
    clear * - hRW_sum7 e0 e1 e4 e5 e6 e7 e8; omega
  have hRW_free : RW12.card ≤ freeW12 badE := by
    have hb_le : ∀ a b c : Bool, b2n (a && b && c) ≤ b2n a := by intro a b c; cases a <;> cases b <;> cases c <;> decide
    have hle : freeW12_2 ≤ freeW12 badE := by
      dsimp only [freeW12_2, freeW12]
      have h0 := hb_le (!bit badE 0) (Nat.blt 0 remA0) (Nat.blt 0 remA1)
      have h1 := hb_le (!bit badE 1) (Nat.blt 0 remA0) (Nat.blt 0 remA2)
      have h4 := hb_le (!bit badE 4) (Nat.blt 0 remA1) (Nat.blt 0 remA2)
      have h5 := hb_le (!bit badE 5) (Nat.blt 0 remA1) (Nat.blt 0 remA3)
      have h6 := hb_le (!bit badE 6) (Nat.blt 0 remA1) (Nat.blt 0 remA4)
      have h7 := hb_le (!bit badE 7) (Nat.blt 0 remA2) (Nat.blt 0 remA3)
      have h8 := hb_le (!bit badE 8) (Nat.blt 0 remA2) (Nat.blt 0 remA4)
      clear * - h0 h1 h4 h5 h6 h7 h8; omega
    exact hRW_free2.trans hle
  have hRW_sumW : ∑ k : Fin 5, (RW12.filter fun q => ws k ∈ q.1).card = 2 * RW12.card := by
    have h2 : ∀ q ∈ RW12, (q.1 ∩ W).card = 2 := fun q hq => by
      rw [inter_eq_left.mpr (mem_filter.mp hq).2.2.1]; exact pair2 (hA.1 q (mem_filter.mp hq).1).1
    have hinc := sum_inter_incidence RW12 Prod.fst W
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm, sa0_sum_W hws_inj hWeq] at hinc
    rw [sa0_sum_fin5]; exact hinc.symm
  have hRW_sp : RW12.card ≤ (126 - 6 * (rMinE + 3 + exT) - spBase) / 2 := by
    have hk0 : 1 + p0v + pop3 fu0 + (RW12.filter fun q => ws 0 ∈ q.1).card ≤ ac A (ws 0) := (hfu_pop 0).1
    have hk1 : 1 + p1v + pop3 fu1 + (RW12.filter fun q => ws 1 ∈ q.1).card ≤ ac A (ws 1) := (hfu_pop 1).1
    have hk2 : 1 + p2v + pop3 fu2 + (RW12.filter fun q => ws 2 ∈ q.1).card ≤ ac A (ws 2) := (hfu_pop 2).1
    have hk3 : 0 + p3v + pop3 fu3 + (RW12.filter fun q => ws 3 ∈ q.1).card ≤ ac A (ws 3) := (hfu_pop 3).1
    have hk4 : 0 + p4v + pop3 fu4 + (RW12.filter fun q => ws 4 ∈ q.1).card ≤ ac A (ws 4) := (hfu_pop 4).1
    have hr0 : r0v ≤ rdeg M A (ws 0) := hr_le 0
    have hr1 : r1v ≤ rdeg M A (ws 1) := hr_le 1
    have hr2 : r2v ≤ rdeg M A (ws 2) := hr_le 2
    have hr3 : r3v ≤ rdeg M A (ws 3) := hr_le 3
    have hr4 : r4v ≤ rdeg M A (ws 4) := hr_le 4
    have ha0 : ac30 ≤ ac A (ws 0) := hac3_le 0
    have ha1 : ac31 ≤ ac A (ws 1) := hac3_le 1
    have ha2 : ac32 ≤ ac A (ws 2) := hac3_le 2
    have ha3 : ac33 ≤ ac A (ws 3) := hac3_le 3
    have ha4 : ac34 ≤ ac A (ws 4) := hac3_le 4
    have hpd0 := residual_split hA (ws 0); have hpd1 := residual_split hA (ws 1)
    have hpd2 := residual_split hA (ws 2); have hpd3 := residual_split hA (ws 3); have hpd4 := residual_split hA (ws 4)
    rw [sa0_sum_fin5] at hRW_sumW
    have h5 : (1 + p0v + pop3 fu0) + (1 + p1v + pop3 fu1) + (1 + p2v + pop3 fu2) +
        (p3v + pop3 fu3) + (p4v + pop3 fu4) + 2 * RW12.card ≤
        ac A (ws 0) + ac A (ws 1) + ac A (ws 2) + ac A (ws 3) + ac A (ws 4) := by
      clear * - hRW_sumW hk0 hk1 hk2 hk3 hk4; omega
    have hsub_each : ∀ a b : Nat, a - (a - b) ≤ b := fun a b => by omega
    have hb0 := hsub_each ac30 (1 + p0v + pop3 fu0)
    have hb1 := hsub_each ac31 (1 + p1v + pop3 fu1)
    have hb2 := hsub_each ac32 (1 + p2v + pop3 fu2)
    have hb3 := hsub_each ac33 (p3v + pop3 fu3)
    have hb4 := hsub_each ac34 (p4v + pop3 fu4)
    have hspB_le : spBase ≤ 9 + spY_lo + (r0v + r1v + r2v + r3v + r4v) +
        ((1 + p0v + pop3 fu0) + (1 + p1v + pop3 fu1) + (1 + p2v + pop3 fu2) +
        (p3v + pop3 fu3) + (p4v + pop3 fu4)) := by
      dsimp only [spBase, spRaw, sumPaidAll, pAll0, pAll1, pAll2, pAll3, pAll4]
      clear * - hb0 hb1 hb2 hb3 hb4; omega
    have htot : spBase + 2 * RW12.card ≤ ∑ v : V, pd M v := by
      clear * - hsp_split hspY_lo hspB_le h5 hr0 hr1 hr2 hr3 hr4 hpd0 hpd1 hpd2 hpd3 hpd4; omega
    clear * - hsp126 htot; omega
  have hrW_final : RW12.card ≤ rWMax2 := by
    dsimp only [rWMax2, rWMax]; simp only [minN_eq]
    exact le_min (le_min hRW_6 (le_min hRW_free hRW_acSl12)) (le_min hRW_free2 (le_min hRW_rem12 hRW_sp))
  refine ⟨hrW_final, fun remQ hremQ => ?_⟩
  have hqc_le : ∀ j : Fin 3,
      (match j.1 with | 0 => qc0 | 1 => qc1 | _ => qc2) ≤
      (A.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩ ∧ q.1 ⊆ Y).card := fun j => by
    have h1 := hAYU_df j; have h2 := hAWU_acap j
    fin_cases j
    · change df0 ≤ (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card at h1
      change (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ acap0 at h2
      change qc0 ≤ (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card; dsimp only [qc0]; split_ifs with hlt
      · have hlt' := Nat.blt_eq.mp hlt; clear * - h1 h2 hlt'; omega
      · exact Nat.zero_le _
    · change df1 ≤ (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card at h1
      change (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ acap1 at h2
      change qc1 ≤ (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card; dsimp only [qc1]; split_ifs with hlt
      · have hlt' := Nat.blt_eq.mp hlt; clear * - h1 h2 hlt'; omega
      · exact Nat.zero_le _
    · change df2 ≤ (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card at h1
      change (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card ≤ acap2 at h2
      change qc2 ≤ (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card; dsimp only [qc2]; split_ifs with hlt
      · have hlt' := Nat.blt_eq.mp hlt; clear * - h1 h2 hlt'; omega
      · exact Nat.zero_le _
  have hAWUc_split : AWU_c.card =
      (if bit csz2 0 then (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card else 0) +
      (if bit csz2 1 then (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card else 0) +
      (if bit csz2 2 then (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card else 0) := by
    have hgrp := sum_group_colors AWU_c U3 Prod.snd (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at hgrp
    have hlhs : AWU_c.filter (fun q => q.2 ∈ U3) = AWU_c := filter_true_of_mem fun q hq => by
      obtain ⟨j, _, hqc⟩ := (mem_filter.mp hq).2.1; rw [hqc]; fin_cases j <;> simp [U3]
    rw [hlhs, sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
        sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))] at hgrp
    have hpiece : ∀ j : Fin 3, (AWU_c.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩).card =
        if bit csz2 j.1 then (A.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩ ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card else 0 := fun j => by
      cases hb : bit csz2 j.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun q hq hqc => ?_)
        obtain ⟨j', hcj', hqc'⟩ := (mem_filter.mp hq).2.1
        have hjj : j' = j := Fin.ext (by have := his_inj (hqc'.symm.trans hqc); simpa using congrArg Fin.val this)
        subst hjj; exact Bool.false_ne_true (hb.symm.trans hcj')
      · simp only [↓reduceIte]; congr 1; ext q; simp only [AWU_c, mem_filter]
        exact ⟨fun ⟨⟨a, _, c, d⟩, b⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, ⟨j, hb, b⟩, c, d⟩, b⟩⟩
    have p0' : (AWU_c.filter fun q => q.2 = is 1).card = if bit csz2 0 then (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card else 0 := hpiece 0
    have p1' : (AWU_c.filter fun q => q.2 = is 2).card = if bit csz2 1 then (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card else 0 := hpiece 1
    have p2' : (AWU_c.filter fun q => q.2 = is 3).card = if bit csz2 2 then (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card else 0 := hpiece 2
    rw [← hgrp, p0', p1', p2']; omega
  have hAWUc_ge : defCsz2 - 2 * (remQ - qOther) ≤ AWU_c.card := by
    have hd0 : df0 ≤ (A.filter fun q => q.2 = is 1 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card := hAYU_df 0
    have hd1 : df1 ≤ (A.filter fun q => q.2 = is 2 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card := hAYU_df 1
    have hd2 : df2 ≤ (A.filter fun q => q.2 = is 3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty).card + 2 * (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card := hAYU_df 2
    have hq0 : qc0 ≤ (A.filter fun q => q.2 = is 1 ∧ q.1 ⊆ Y).card := hqc_le 0
    have hq1 : qc1 ≤ (A.filter fun q => q.2 = is 2 ∧ q.1 ⊆ Y).card := hqc_le 1
    have hq2 : qc2 ≤ (A.filter fun q => q.2 = is 3 ∧ q.1 ⊆ Y).card := hqc_le 2
    dsimp only [defCsz2, qOther]
    cases b0 : bit csz2 0 <;> cases b1 : bit csz2 1 <;> cases b2 : bit csz2 2 <;>
      (simp only [b0, b1, b2, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAWUc_split ⊢;
       clear * - hd0 hd1 hd2 hq0 hq1 hq2 hAWUc_split hAYU_tot hremQ; omega)
  have hAWUc_sumW : ∑ k : Fin 5, (AWU_c.filter fun q => ws k ∈ q.1).card = AWU_c.card := by
    have h1W : ∀ q ∈ AWU_c, (q.1 ∩ W).card = 1 := fun q hq => by
      obtain ⟨hqA, _, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hq
      obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp hw).1
      have hne : y ≠ w := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h ▸ (mem_inter.mp hw).2)
      have hyz : y = z := (show y = w ∨ y = z by simpa [hqe] using (mem_inter.mp hy).1).resolve_left hne
      rw [← hyz] at hqe
      have heq : q.1 ∩ W = {w} := by
        ext u; simp only [mem_inter, mem_singleton, hqe, mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun h => (disjoint_left.mp hdisj_YW (h ▸ (mem_inter.mp hy).2) h2).elim), fun h => ⟨Or.inl h, h ▸ (mem_inter.mp hw).2⟩⟩
      rw [heq, card_singleton]
    have hinc := sum_inter_incidence AWU_c Prod.fst W
    rw [sum_congr rfl h1W, sum_const, smul_eq_mul, mul_one, sa0_sum_W hws_inj hWeq] at hinc
    rw [sa0_sum_fin5]; exact hinc.symm
  have hk_step : ∀ k : Fin 5,
      let ac3k := match k.1 with | 0 => ac30 | 1 => ac31 | 2 => ac32 | 3 => ac33 | _ => ac34
      let pAllk := match k.1 with | 0 => pAll0 | 1 => pAll1 | 2 => pAll2 | 3 => pAll3 | _ => pAll4
      let fck := match k.1 with | 0 => fc0 | 1 => fc1 | 2 => fc2 | 3 => fc3 | _ => fc4
      ac3k + (AWU_c.filter fun q => ws k ∈ q.1).card ≤ ac A (ws k) + minN pAllk (pop3 fck) := fun k => by
    obtain ⟨_, hfc, hac⟩ := hfu_pop k; have ha := hac3_le k
    fin_cases k
    · change (AWU_c.filter fun q => ws 0 ∈ q.1).card ≤ pop3 fc0 at hfc; change 1 + p0v + pop3 fu0 + (AWU_c.filter fun q => ws 0 ∈ q.1).card ≤ ac A (ws 0) at hac; change ac30 ≤ ac A (ws 0) at ha
      change ac30 + (AWU_c.filter fun q => ws 0 ∈ q.1).card ≤ ac A (ws 0) + minN pAll0 (pop3 fc0); dsimp only [pAll0]; rw [minN_eq]; clear * - hfc hac ha; omega
    · change (AWU_c.filter fun q => ws 1 ∈ q.1).card ≤ pop3 fc1 at hfc; change 1 + p1v + pop3 fu1 + (AWU_c.filter fun q => ws 1 ∈ q.1).card ≤ ac A (ws 1) at hac; change ac31 ≤ ac A (ws 1) at ha
      change ac31 + (AWU_c.filter fun q => ws 1 ∈ q.1).card ≤ ac A (ws 1) + minN pAll1 (pop3 fc1); dsimp only [pAll1]; rw [minN_eq]; clear * - hfc hac ha; omega
    · change (AWU_c.filter fun q => ws 2 ∈ q.1).card ≤ pop3 fc2 at hfc; change 1 + p2v + pop3 fu2 + (AWU_c.filter fun q => ws 2 ∈ q.1).card ≤ ac A (ws 2) at hac; change ac32 ≤ ac A (ws 2) at ha
      change ac32 + (AWU_c.filter fun q => ws 2 ∈ q.1).card ≤ ac A (ws 2) + minN pAll2 (pop3 fc2); dsimp only [pAll2]; rw [minN_eq]; clear * - hfc hac ha; omega
    · change (AWU_c.filter fun q => ws 3 ∈ q.1).card ≤ pop3 fc3 at hfc; change 0 + p3v + pop3 fu3 + (AWU_c.filter fun q => ws 3 ∈ q.1).card ≤ ac A (ws 3) at hac; change ac33 ≤ ac A (ws 3) at ha
      change ac33 + (AWU_c.filter fun q => ws 3 ∈ q.1).card ≤ ac A (ws 3) + minN pAll3 (pop3 fc3); dsimp only [pAll3]; rw [minN_eq]; clear * - hfc hac ha; omega
    · change (AWU_c.filter fun q => ws 4 ∈ q.1).card ≤ pop3 fc4 at hfc; change 0 + p4v + pop3 fu4 + (AWU_c.filter fun q => ws 4 ∈ q.1).card ≤ ac A (ws 4) at hac; change ac34 ≤ ac A (ws 4) at ha
      change ac34 + (AWU_c.filter fun q => ws 4 ∈ q.1).card ≤ ac A (ws 4) + minN pAll4 (pop3 fc4); dsimp only [pAll4]; rw [minN_eq]; clear * - hfc hac ha; omega
  have s0 : ac30 + (AWU_c.filter fun q => ws 0 ∈ q.1).card ≤ ac A (ws 0) + minN pAll0 (pop3 fc0) := hk_step 0
  have s1 : ac31 + (AWU_c.filter fun q => ws 1 ∈ q.1).card ≤ ac A (ws 1) + minN pAll1 (pop3 fc1) := hk_step 1
  have s2 : ac32 + (AWU_c.filter fun q => ws 2 ∈ q.1).card ≤ ac A (ws 2) + minN pAll2 (pop3 fc2) := hk_step 2
  have s3 : ac33 + (AWU_c.filter fun q => ws 3 ∈ q.1).card ≤ ac A (ws 3) + minN pAll3 (pop3 fc3) := hk_step 3
  have s4 : ac34 + (AWU_c.filter fun q => ws 4 ∈ q.1).card ≤ ac A (ws 4) + minN pAll4 (pop3 fc4) := hk_step 4
  have hr0 : r0v ≤ rdeg M A (ws 0) := hr_le 0
  have hr1 : r1v ≤ rdeg M A (ws 1) := hr_le 1
  have hr2 : r2v ≤ rdeg M A (ws 2) := hr_le 2
  have hr3 : r3v ≤ rdeg M A (ws 3) := hr_le 3
  have hr4 : r4v ≤ rdeg M A (ws 4) := hr_le 4
  have ha0 : ac30 ≤ ac A (ws 0) := hac3_le 0
  have ha1 : ac31 ≤ ac A (ws 1) := hac3_le 1
  have ha2 : ac32 ≤ ac A (ws 2) := hac3_le 2
  have ha3 : ac33 ≤ ac A (ws 3) := hac3_le 3
  have ha4 : ac34 ≤ ac A (ws 4) := hac3_le 4
  have hpd0 := residual_split hA (ws 0); have hpd1 := residual_split hA (ws 1)
  have hpd2 := residual_split hA (ws 2); have hpd3 := residual_split hA (ws 3); have hpd4 := residual_split hA (ws 4)
  rw [sa0_sum_fin5] at hAWUc_sumW
  generalize (defCsz2 - 2 * (remQ - qOther)) = D at hAWUc_ge ⊢
  dsimp only [spRaw, sumPaidCsz2]
  clear * - hsp_split hspY_lo hAWUc_ge hAWUc_sumW s0 s1 s2 s3 s4 hr0 hr1 hr2 hr3 hr4 ha0 ha1 ha2 ha3 ha4 hpd0 hpd1 hpd2 hpd3 hpd4
  omega
lemma subA0_Y_U3_counts {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hYeq : Y = nb (remaining M A) x) (hYcard : Y.card = 6)
    (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4})
    (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W) (hun_V : insert x Y ∪ W = univ)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0))
    (hux : used c A x = {is 0, is 1, is 2, is 3})
    (hA0 : (({x, ws 0} : B), is 0) ∈ A) (hA1 : (({x, ws 1} : B), is 1) ∈ A) (hA2 : (({x, ws 2} : B), is 2) ∈ A)
    {B1 B2 T0 : ↑(Triples M)} (hT0 : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    (hB1c : c B1 = is 1) (hB2c : c B2 = is 2)
    (hrx : rdeg M A x = 6) (hacx : ac A x = 3) (htdx : td M x = 1)
    (hF4_sub_Y : ∀ y ∈ Y, a1a0_F4 M c A x p0 ⊆ used c A y)
    (hnoAY : ∀ q ∈ A, q.2 ∈ a1a0_F4 M c A x p0 → ¬ q.1 ⊆ Y)
    (hno_xY : ∀ y ∈ Y, ∀ q ∈ A, ¬ (x ∈ q.1 ∧ y ∈ q.1))
    {m1 m2 : Nat}
    (hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    {p0v p1v p2v p3v p4v nw0 nw1 nw2 nw3 nw4 ma0 ma1 ma2 ma3 ma4 r3v r4v u0v u1v u2v u3v u4v : Nat}
    (hpz : ∀ k : Fin 5,
      (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card =
        match k.1 with | 0 => p0v | 1 => p1v | 2 => p2v | 3 => p3v | _ => p4v)
    (hnw : ∀ k : Fin 5,
      (match k.1 with | 0 => nw0 | 1 => nw1 | 2 => nw2 | 3 => nw3 | _ => nw4) ≤ (nb (remaining M A) (ws k) ∩ Y).card)
    (hma : ∀ k : Fin 5,
      ac A (ws k) ≤ match k.1 with | 0 => ma0 | 1 => ma1 | 2 => ma2 | 3 => ma3 | _ => ma4)
    (hr3 : r3v ≤ rdeg M A (ws 3)) (hr4 : r4v ≤ rdeg M A (ws 4))
    (hcsz3_34 : csz c (is 3) = 1 → pd M (ws 3) + pd M (ws 4) ≤ 6)
    (hu_bit : ∀ k : Fin 5, ∀ j : Fin 3,
      bit (match k.1 with | 0 => u0v | 1 => u1v | 2 => u2v | 3 => u3v | _ => u4v) j.1 =
      decide (is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k))) :
    let P := p0v + p1v + p2v + p3v + p4v
    let eRYW := nw0 + nw1 + nw2 + nw3 + nw4
    let hb0 := 12 + P - eRYW
    let sl34Cap := if csz c (is 3) == 1 then 6 - r3v - r4v - p3v - p4v else 99
    let cy0 := minN (ma0 - 1 - p0v) (6 - nw0 - p0v - uYW m1 m2 0)
    let cy1 := minN (ma1 - 1 - p1v) (6 - nw1 - p1v - uYW m1 m2 1)
    let cy2 := minN (ma2 - 1 - p2v) (6 - nw2 - p2v - uYW m1 m2 2)
    let cy3 := minN (minN (ma3 - p3v) (6 - nw3 - p3v - uYW m1 m2 3)) sl34Cap
    let cy4 := minN (minN (ma4 - p4v) (6 - nw4 - p4v - uYW m1 m2 4)) sl34Cap
    let sl012 := cy0 + cy1 + cy2
    let sl34 := minN (cy3 + cy4) sl34Cap
    let aCapOf (j : Nat) : Nat :=
      (b2n (Nat.blt 0 cy0 && !bit (buW m1 m2 0) j && bit u0v j) +
       b2n (Nat.blt 0 cy1 && !bit (buW m1 m2 1) j && bit u1v j) +
       b2n (Nat.blt 0 cy2 && !bit (buW m1 m2 2) j && bit u2v j)) +
      minN (b2n (Nat.blt 0 cy3 && !bit (buW m1 m2 3) j && bit u3v j) +
            b2n (Nat.blt 0 cy4 && !bit (buW m1 m2 4) j && bit u4v j)) sl34Cap
    let sA := minN (sl012 + sl34) (aCapOf 0 + aCapOf 1 + aCapOf 2)
    let U3 : Finset I := {is 1, is 2, is 3}
    let AWU (j : Fin 3) := A.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩ ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty
    let AYU (j : Fin 3) := A.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩ ∧ q.1 ⊆ Y
    let tY_ext (j : Fin 3) := ∑ T ∈ (cblk c (is ⟨j.1 + 1, by omega⟩)).erase (match j.1 with | 0 => B1 | 1 => B2 | _ => T0), (T.1 ∩ Y).card;
    (∀ j : Fin 3, (Y.filter fun y => is ⟨j.1 + 1, by omega⟩ ∈ used c A y).card =
      (match j.1 with | 0 => (B1.1 ∩ Y).card | 1 => (B2.1 ∩ Y).card | _ => 0) + tY_ext j + (AWU j).card + 2 * (AYU j).card) ∧
    (∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card =
      (AWU 0).card + (AWU 1).card + (AWU 2).card + 2 * ((AYU 0).card + (AYU 1).card + (AYU 2).card)) ∧
    (∀ j : Fin 3, (AWU j).card ≤ aCapOf j.1) ∧
    ((AWU 0).card + (AWU 1).card + (AWU 2).card ≤ sA) ∧
    (6 + eRYW + P + (∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card) ≤ ∑ y ∈ Y, pd M y) ∧
    (((B1.1 ∩ Y).card + (B2.1 ∩ Y).card + tY_ext 0 + tY_ext 1 + tY_ext 2) +
     ((Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card + (Y.filter fun y => is 3 ∈ used c A y).card) ≤ hb0) ∧
    (40 + eRYW + (∑ k : Fin 5, (rdeg M A (ws k) + (used c A (ws k)).card)) +
     ((Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card + (Y.filter fun y => is 3 ∈ used c A y).card) ≤ 100) := by
  intro P eRYW hb0 sl34Cap cy0 cy1 cy2 cy3 cy4 sl012 sl34 aCapOf sA U3 AWU AYU tY_ext
  have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
  let F4 := a1a0_F4 M c A x p0
  have hU3c : U3.card = 3 := by
    dsimp only [U3]; rw [card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
      card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
  have hF4c : F4.card = 4 := by
    have hu := card_union_of_disjoint hFU.1; rw [hFU.2.1, card_univ, Fintype.card_fin, hU3c] at hu
    dsimp only [F4]; clear * - hu; omega
  have hT0_Y : T0.1 ∩ Y = ∅ := by
    ext v; simp only [mem_inter, notMem_empty, iff_false, not_and]
    intro hvT hvY; rw [hT0] at hvT
    rcases (show v = x ∨ v = ws 3 ∨ v = ws 4 by simpa using hvT) with rfl | rfl | rfl
    · exact hxY hvY
    · exact disjoint_left.mp hdisj_YW hvY (by rw [hWeq]; simp)
    · exact disjoint_left.mp hdisj_YW hvY (by rw [hWeq]; simp)
  have hcov_eq : ∀ j : Fin 3, (Y.filter fun y => is ⟨j.1 + 1, by omega⟩ ∈ used c A y).card =
      (match j.1 with | 0 => (B1.1 ∩ Y).card | 1 => (B2.1 ∩ Y).card | _ => 0) + tY_ext j + (AWU j).card + 2 * (AYU j).card := fun j => by
    let col := is ⟨j.1 + 1, by omega⟩
    let YT := (cblk c col).biUnion fun T => T.1 ∩ Y
    let YW := (AWU j).biUnion fun q => q.1 ∩ Y
    let YY := (AYU j).biUnion fun q => q.1 ∩ Y
    have hT_disj : ((cblk c col) : Set ↑(Triples M)).PairwiseDisjoint fun T => T.1 ∩ Y := fun T1 h1 T2 h2 hne => by
      change Disjoint _ _; rw [disjoint_left]; intro y hy1 hy2
      exact hc T1 T2 hne ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy1).1, (mem_inter.mp hy2).1⟩⟩
        ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
    have hYT_card : YT.card = (match j.1 with | 0 => (B1.1 ∩ Y).card | 1 => (B2.1 ∩ Y).card | _ => 0) + tY_ext j := by
      rw [card_biUnion hT_disj]
      let base := match j.1 with | 0 => B1 | 1 => B2 | _ => T0
      have hbm : base ∈ cblk c col := mem_filter.mpr ⟨mem_attach _ _, by fin_cases j; exact hB1c; exact hB2c; exact hT0c⟩
      rw [← add_sum_erase _ _ hbm]
      fin_cases j
      · rfl
      · rfl
      · change (T0.1 ∩ Y).card + tY_ext 2 = 0 + tY_ext 2; rw [hT0_Y, card_empty]
    have hW_card : YW.card = (AWU j).card := by
      have h1Y : ∀ q ∈ AWU j, (q.1 ∩ Y).card = 1 := fun q hq => by
        obtain ⟨hqA, _, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hq
        obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp hy).1
        have hne : w ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h ▸ (mem_inter.mp hw).2)
        have hwz : w = z := (show w = y ∨ w = z by simpa [hqe] using (mem_inter.mp hw).1).resolve_left hne
        rw [← hwz] at hqe
        have heq : q.1 ∩ Y = {y} := by
          ext u; simp only [mem_inter, mem_singleton, hqe, mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun h => (disjoint_left.mp hdisj_YW h2 (h ▸ (mem_inter.mp hw).2)).elim), fun h => ⟨Or.inl h, h ▸ (mem_inter.mp hy).2⟩⟩
        rw [heq, card_singleton]
      have hd : ((AWU j) : Set Entry).PairwiseDisjoint fun q => q.1 ∩ Y := fun q1 h1 q2 h2 hne => by
        change Disjoint _ _; rw [disjoint_left]; intro y hy1 hy2
        exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2
          ((mem_filter.mp h1).2.1.trans (mem_filter.mp h2).2.1.symm)) (mem_inter.mp hy1).1 (mem_inter.mp hy2).1
      rw [card_biUnion hd, sum_congr rfl h1Y, sum_const, smul_eq_mul, mul_one]
    have hY_card : YY.card = 2 * (AYU j).card := by
      have h2Y : ∀ q ∈ AYU j, (q.1 ∩ Y).card = 2 := fun q hq => by
        rw [inter_eq_left.mpr (mem_filter.mp hq).2.2]; exact pair2 (hA.1 q (mem_filter.mp hq).1).1
      have hd : ((AYU j) : Set Entry).PairwiseDisjoint fun q => q.1 ∩ Y := fun q1 h1 q2 h2 hne => by
        change Disjoint _ _; rw [disjoint_left]; intro y hy1 hy2
        exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hne).2
          ((mem_filter.mp h1).2.1.trans (mem_filter.mp h2).2.1.symm)) (mem_inter.mp hy1).1 (mem_inter.mp hy2).1
      rw [card_biUnion hd, sum_congr rfl h2Y, sum_const, smul_eq_mul, mul_comm]
    have hd_TW : Disjoint YT YW := disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨T, hT, hyT⟩ := mem_biUnion.mp h1; obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp h2
      exact disjoint_left.mp ((hA.1 q (mem_filter.mp hq).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hq).2.1.symm))
        (mem_inter.mp hyT).1 (mem_inter.mp hyq).1
    have hd_TY : Disjoint YT YY := disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨T, hT, hyT⟩ := mem_biUnion.mp h1; obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp h2
      exact disjoint_left.mp ((hA.1 q (mem_filter.mp hq).1).2 T ((mem_filter.mp hT).2.trans (mem_filter.mp hq).2.1.symm))
        (mem_inter.mp hyT).1 (mem_inter.mp hyq).1
    have hd_WY : Disjoint YW YY := disjoint_left.mpr fun y h1 h2 => by
      obtain ⟨q1, h1', hy1⟩ := mem_biUnion.mp h1; obtain ⟨q2, h2', hy2⟩ := mem_biUnion.mp h2
      have hne : q1 ≠ q2 := fun h => by
        obtain ⟨w, hw⟩ := (mem_filter.mp h1').2.2.1
        exact disjoint_left.mp hdisj_YW ((mem_filter.mp h2').2.2 (h ▸ (mem_inter.mp hw).1)) (mem_inter.mp hw).2
      exact disjoint_left.mp ((hA.2 q1 (mem_filter.mp h1').1 q2 (mem_filter.mp h2').1 hne).2
        ((mem_filter.mp h1').2.1.trans (mem_filter.mp h2').2.1.symm)) (mem_inter.mp hy1).1 (mem_inter.mp hy2).1
    have hun : YT ∪ YW ∪ YY = Y.filter fun y => col ∈ used c A y := by
      ext y; simp only [YT, YW, YY, mem_union, mem_biUnion, mem_inter, mem_filter]
      constructor
      · rintro ((⟨T, hT, hyT, hyY⟩ | ⟨q, hq, hyq, hyY⟩) | ⟨q, hq, hyq, hyY⟩)
        · exact ⟨hyY, mem_union_left _ (mem_tc.mpr ⟨T, hyT, (mem_filter.mp hT).2⟩)⟩
        · exact ⟨hyY, mem_union_right _ (mem_pc.mpr ⟨q, (mem_filter.mp hq).1, hyq, (mem_filter.mp hq).2.1⟩)⟩
        · exact ⟨hyY, mem_union_right _ (mem_pc.mpr ⟨q, (mem_filter.mp hq).1, hyq, (mem_filter.mp hq).2.1⟩)⟩
      · rintro ⟨hyY, hcol⟩
        rcases mem_union.mp hcol with ht | hp
        · obtain ⟨T, hyT, hTc⟩ := mem_tc.mp ht
          exact Or.inl (Or.inl ⟨T, mem_filter.mpr ⟨mem_attach _ _, hTc⟩, hyT, hyY⟩)
        · obtain ⟨q, hqA, hyq, hqc⟩ := mem_pc.mp hp
          obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hyq
          have hzx : z ≠ x := fun h => hno_xY y hyY q hqA ⟨h ▸ hqe ▸ by simp, hyq⟩
          rcases mem_union.mp (hun_V ▸ mem_univ z) with h1 | hzW
          · have hzY : z ∈ Y := (mem_insert.mp h1).resolve_left hzx
            have hqY : q.1 ⊆ Y := by rw [hqe]; intro u hu; rcases (show u = y ∨ u = z by simpa using hu) with rfl | rfl; exact hyY; exact hzY
            exact Or.inr ⟨q, mem_filter.mpr ⟨hqA, hqc, hqY⟩, hyq, hyY⟩
          · exact Or.inl (Or.inr ⟨q, mem_filter.mpr ⟨hqA, hqc, ⟨z, mem_inter.mpr ⟨hqe ▸ by simp, hzW⟩⟩, ⟨y, mem_inter.mpr ⟨hyq, hyY⟩⟩⟩, hyq, hyY⟩)
    rw [← hun, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_TY, hd_WY⟩), card_union_of_disjoint hd_TW,
        hYT_card, hW_card, hY_card]
  have hsum_acU3 : ∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card =
      (AWU 0).card + (AWU 1).card + (AWU 2).card + 2 * ((AYU 0).card + (AYU 1).card + (AYU 2).card) := by
    let AUY := A.filter fun q => q.2 ∈ U3 ∧ (q.1 ∩ Y).Nonempty
    have hinc : ∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card = ∑ q ∈ AUY, (q.1 ∩ Y).card := by
      rw [sum_inter_incidence AUY Prod.fst Y]
      refine sum_congr rfl fun y hy => ?_; congr 1; ext q; simp only [AUY, mem_filter]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b, ⟨y, mem_inter.mpr ⟨c, hy⟩⟩⟩, c⟩, fun ⟨⟨a, b, _⟩, c⟩ => ⟨a, b, c⟩⟩
    have hgrp := sum_group_colors AUY U3 Prod.snd (fun q => (q.1 ∩ Y).card)
    have hlhs : AUY.filter (fun q => q.2 ∈ U3) = AUY := filter_true_of_mem fun q hq => (mem_filter.mp hq).2.1
    rw [hlhs, sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
        sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))] at hgrp
    have hcol_sum : ∀ j : Fin 3, ∑ q ∈ AUY.filter (fun q => q.2 = is ⟨j.1 + 1, by omega⟩), (q.1 ∩ Y).card =
        (AWU j).card + 2 * (AYU j).card := fun j => by
      have hd : Disjoint (AWU j) (AYU j) := disjoint_left.mpr fun q h1 h2 => by
        obtain ⟨w, hw⟩ := (mem_filter.mp h1).2.2.1
        exact disjoint_left.mp hdisj_YW ((mem_filter.mp h2).2.2 (mem_inter.mp hw).1) (mem_inter.mp hw).2
      have hu : AWU j ∪ AYU j = AUY.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩ := by
        ext q; simp only [AWU, AYU, AUY, mem_union, mem_filter]
        constructor
        · rintro (⟨hqA, hqc, _, hqY⟩ | ⟨hqA, hqc, hqY⟩)
          · exact ⟨⟨hqA, by rw [hqc]; fin_cases j <;> simp [U3], hqY⟩, hqc⟩
          · obtain ⟨y, _, _, hqe⟩ := card_eq_two.mp (pair2 (hA.1 q hqA).1)
            exact ⟨⟨hqA, by rw [hqc]; fin_cases j <;> simp [U3], ⟨y, mem_inter.mpr ⟨by rw [hqe]; simp, hqY (by rw [hqe]; simp)⟩⟩⟩, hqc⟩
        · rintro ⟨⟨hqA, _, ⟨y, hy⟩⟩, hqc⟩
          obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp hy).1
          have hzx : z ≠ x := fun h => hno_xY y (mem_inter.mp hy).2 q hqA ⟨h ▸ hqe ▸ by simp, (mem_inter.mp hy).1⟩
          rcases mem_union.mp (hun_V ▸ mem_univ z) with h1 | hzW
          · have hzY : z ∈ Y := (mem_insert.mp h1).resolve_left hzx
            exact Or.inr ⟨hqA, hqc, by rw [hqe]; intro u hu; rcases (show u = y ∨ u = z by simpa using hu) with rfl | rfl; exact (mem_inter.mp hy).2; exact hzY⟩
          · exact Or.inl ⟨hqA, hqc, ⟨z, mem_inter.mpr ⟨hqe ▸ by simp, hzW⟩⟩, ⟨y, hy⟩⟩
      rw [← hu, sum_union hd]
      have h1 : ∀ q ∈ AWU j, (q.1 ∩ Y).card = 1 := fun q hq => by
        obtain ⟨hqA, _, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hq
        obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp hy).1
        have hne : w ≠ y := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h ▸ (mem_inter.mp hw).2)
        have hwz : w = z := (show w = y ∨ w = z by simpa [hqe] using (mem_inter.mp hw).1).resolve_left hne
        rw [← hwz] at hqe
        have heq : q.1 ∩ Y = {y} := by
          ext u; simp only [mem_inter, mem_singleton, hqe, mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun h => (disjoint_left.mp hdisj_YW h2 (h ▸ (mem_inter.mp hw).2)).elim), fun h => ⟨Or.inl h, h ▸ (mem_inter.mp hy).2⟩⟩
        rw [heq, card_singleton]
      have h2 : ∀ q ∈ AYU j, (q.1 ∩ Y).card = 2 := fun q hq => by
        rw [inter_eq_left.mpr (mem_filter.mp hq).2.2]; exact pair2 (hA.1 q (mem_filter.mp hq).1).1
      rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    have s0 : ∑ q ∈ AUY.filter (fun q => q.2 = is 1), (q.1 ∩ Y).card = (AWU 0).card + 2 * (AYU 0).card := hcol_sum 0
    have s1 : ∑ q ∈ AUY.filter (fun q => q.2 = is 2), (q.1 ∩ Y).card = (AWU 1).card + 2 * (AYU 1).card := hcol_sum 1
    have s2 : ∑ q ∈ AUY.filter (fun q => q.2 = is 3), (q.1 ∩ Y).card = (AWU 2).card + 2 * (AYU 2).card := hcol_sum 2
    rw [hinc, ← hgrp, s0, s1, s2]; omega
  let AWU_all := A.filter fun q => q.2 ∈ U3 ∧ (q.1 ∩ W).Nonempty ∧ (q.1 ∩ Y).Nonempty
  have hAWU_all_eq : AWU_all.card = (AWU 0).card + (AWU 1).card + (AWU 2).card := by
    have hgrp := sum_group_colors AWU_all U3 Prod.snd (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at hgrp
    have hlhs : AWU_all.filter (fun q => q.2 ∈ U3) = AWU_all := filter_true_of_mem fun q hq => (mem_filter.mp hq).2.1
    rw [hlhs, sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
        sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))] at hgrp
    have hfe : ∀ j : Fin 3, (AWU_all.filter fun q => q.2 = is ⟨j.1 + 1, by omega⟩) = AWU j := fun j => by
      ext q; simp only [AWU_all, AWU, mem_filter]
      exact ⟨fun ⟨⟨a, _, c, d⟩, b⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, by rw [b]; fin_cases j <;> simp [U3], c, d⟩, b⟩⟩
    have e0 : (AWU_all.filter fun q => q.2 = is 1) = AWU 0 := hfe 0
    have e1 : (AWU_all.filter fun q => q.2 = is 2) = AWU 1 := hfe 1
    have e2 : (AWU_all.filter fun q => q.2 = is 3) = AWU 2 := hfe 2
    rw [← hgrp, e0, e1, e2]; omega
  have hAWU_k_le : ∀ k : Fin 5, (AWU_all.filter fun q => ws k ∈ q.1).card ≤
      match k.1 with | 0 => cy0 | 1 => cy1 | 2 => cy2 | 3 => cy3 | _ => cy4 := fun k => by
    have hwkW : ws k ∈ W := by rw [hWeq]; fin_cases k <;> simp
    have hwkx : ws k ≠ x := fun h => hxW (h ▸ hwkW)
    have hwk_notY : ws k ∉ Y := fun h => disjoint_left.mp hdisj_YW h hwkW
    let Sk := AWU_all.filter fun q => ws k ∈ q.1
    let pzSk := A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
    let AXk := A.filter fun q => x ∈ q.1 ∧ ws k ∈ q.1
    have hd_Sp : Disjoint Sk pzSk := disjoint_left.mpr fun q h1 h2 =>
      disjoint_left.mp hFU.1 (mem_filter.mp h2).2.1 (mem_filter.mp (mem_filter.mp h1).1).2.1
    have hd_Sa : Disjoint Sk AXk := disjoint_left.mpr fun q h1 h2 => by
      obtain ⟨hqW, hwkq⟩ := mem_filter.mp h1
      obtain ⟨hqA, _, _, ⟨y, hy⟩⟩ := mem_filter.mp hqW
      obtain ⟨_, hxq, _⟩ := mem_filter.mp h2
      obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
      have hxe : q.1 = {ws k, x} := by rw [hqe, (show x = ws k ∨ x = z by simpa [hqe] using hxq).resolve_left hwkx.symm]
      rcases (show y = ws k ∨ y = x by simpa [hxe] using (mem_inter.mp hy).1) with rfl | rfl
      · exact hwk_notY (mem_inter.mp hy).2
      · exact hxY (mem_inter.mp hy).2
    have hd_pa : Disjoint pzSk AXk := disjoint_left.mpr fun q h1 h2 => by
      obtain ⟨hqA, _, hwkq, ⟨y, hy⟩⟩ := mem_filter.mp h1; obtain ⟨_, hxq, _⟩ := mem_filter.mp h2
      obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
      have hxe : q.1 = {ws k, x} := by rw [hqe, (show x = ws k ∨ x = z by simpa [hqe] using hxq).resolve_left hwkx.symm]
      rcases (show y = ws k ∨ y = x by simpa [hxe] using (mem_inter.mp hy).1) with rfl | rfl
      · exact hwk_notY (mem_inter.mp hy).2
      · exact hxY (mem_inter.mp hy).2
    have hsub_ai : Sk ∪ pzSk ∪ AXk ⊆ ai A (ws k) :=
      union_subset (union_subset (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
        (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩))
        (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩)
    have hAX_ge : (if k.1 < 3 then 1 else 0) ≤ AXk.card := by
      by_cases hk3 : k.1 < 3
      · rw [if_pos hk3]; fin_cases k
        · exact Finset.one_le_card.mpr ⟨({x, ws 0}, is 0), mem_filter.mpr ⟨hA0, by simp, by simp⟩⟩
        · exact Finset.one_le_card.mpr ⟨({x, ws 1}, is 1), mem_filter.mpr ⟨hA1, by simp, by simp⟩⟩
        · exact Finset.one_le_card.mpr ⟨({x, ws 2}, is 2), mem_filter.mpr ⟨hA2, by simp, by simp⟩⟩
        · simp at hk3
        · simp at hk3
      · rw [if_neg hk3]; exact Nat.zero_le _
    have hle_ma : Sk.card ≤ (match k.1 with | 0 => ma0 | 1 => ma1 | 2 => ma2 | 3 => ma3 | _ => ma4) -
        (if k.1 < 3 then 1 else 0) - (match k.1 with | 0 => p0v | 1 => p1v | 2 => p2v | 3 => p3v | _ => p4v) := by
      have hc' := (card_le_card hsub_ai).trans (hma k)
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_Sa, hd_pa⟩), card_union_of_disjoint hd_Sp, hpz k] at hc'
      clear * - hc' hAX_ge; omega
    have hle_freeY : Sk.card ≤ 6 - (match k.1 with | 0 => nw0 | 1 => nw1 | 2 => nw2 | 3 => nw3 | _ => nw4) -
        (match k.1 with | 0 => p0v | 1 => p1v | 2 => p2v | 3 => p3v | _ => p4v) - uYW m1 m2 k.1 := by
      have hlinM : ∀ b1 ∈ M, ∀ b2 ∈ M, b1 ≠ b2 → (b1 ∩ b2).card ≤ 1 := fun b1 h1 b2 h2 hne =>
        QuadFrame.linear hL b1 (QuadCore.subset hM h1) b2 (QuadCore.subset hM h2) hne
      have hq_Y1 : ∀ q ∈ A, ws k ∈ q.1 → (q.1 ∩ Y).Nonempty → ∃ y ∈ Y, q.1 = {ws k, y} ∧ q.1 ∩ Y = {y} := fun q hqA hwkq ⟨y, hy⟩ => by
        obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
        have hne : y ≠ ws k := fun h => hwk_notY (h ▸ (mem_inter.mp hy).2)
        have hyz : y = z := (show y = ws k ∨ y = z by simpa [hqe] using (mem_inter.mp hy).1).resolve_left hne
        rw [← hyz] at hqe; refine ⟨y, (mem_inter.mp hy).2, hqe, ?_⟩
        ext u; simp only [mem_inter, mem_singleton, hqe, mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => (hwk_notY (h ▸ h2)).elim) id, fun h => ⟨Or.inr h, h ▸ (mem_inter.mp hy).2⟩⟩
      let Y_s := Sk.biUnion fun q => q.1 ∩ Y
      let Y_p := pzSk.biUnion fun q => q.1 ∩ Y
      let Y_e := nb (remaining M A) (ws k) ∩ Y
      let Y_1 := if ws k ∈ B1.1 then B1.1 ∩ Y else ∅
      let Y_2 := if ws k ∈ B2.1 then B2.1 ∩ Y else ∅
      have hbi : ∀ (Q0 : Assign), (∀ q ∈ Q0, q ∈ A ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty) → (Q0.biUnion fun q => q.1 ∩ Y).card = Q0.card := fun Q0 hQ0 => by
        have hd : (Q0 : Set Entry).PairwiseDisjoint fun q => q.1 ∩ Y := fun q1 h1 q2 h2 hne => by
          change Disjoint _ _; rw [disjoint_left]; intro y hy1 hy2
          obtain ⟨y1, _, he1, hi1⟩ := hq_Y1 q1 (hQ0 q1 h1).1 (hQ0 q1 h1).2.1 (hQ0 q1 h1).2.2
          obtain ⟨y2, _, he2, hi2⟩ := hq_Y1 q2 (hQ0 q2 h2).1 (hQ0 q2 h2).2.1 (hQ0 q2 h2).2.2
          dsimp only at hy1 hy2; rw [hi1, mem_singleton] at hy1; rw [hi2, mem_singleton] at hy2
          exact (hA.2 q1 (hQ0 q1 h1).1 q2 (hQ0 q2 h2).1 hne).1 (by rw [he1, he2, ← hy1, ← hy2])
        rw [card_biUnion hd, sum_congr rfl fun q hq => by obtain ⟨y, _, _, hi⟩ := hq_Y1 q (hQ0 q hq).1 (hQ0 q hq).2.1 (hQ0 q hq).2.2; rw [hi, card_singleton],
            sum_const, smul_eq_mul, mul_one]
      have hSk_ok : ∀ q ∈ Sk, q ∈ A ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty := fun q hq => ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2, (mem_filter.mp (mem_filter.mp hq).1).2.2.2⟩
      have hpz_ok : ∀ q ∈ pzSk, q ∈ A ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty := fun q hq => ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
      have hpd_pair : ∀ (e : B) (T : ↑(Triples M)), e ∈ Pairs M → ws k ∈ e → ws k ∈ T.1 → Disjoint (e ∩ Y) (T.1 ∩ Y) := fun e T heM hwke hwkT =>
        disjoint_left.mpr fun y h1 h2 => by
          have hne : e ≠ T.1 := fun h => by have h2' := pair2 heM; have h3 := (mem_filter.mp T.2).2; rw [h] at h2'; clear * - h2' h3; omega
          have hlin := hlinM e (mem_filter.mp heM).1 T.1 (mem_filter.mp T.2).1 hne
          have hwy : ws k ≠ y := fun h => hwk_notY (h ▸ (mem_inter.mp h1).2)
          have hc' := card_le_card (insert_subset (mem_inter.mpr ⟨hwke, hwkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩)))
          rw [card_pair hwy] at hc'; clear * - hlin hc'; omega
      have hd_sp : Disjoint Y_s Y_p := disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨q1, hq1, hy1⟩ := mem_biUnion.mp h1; obtain ⟨q2, hq2, hy2⟩ := mem_biUnion.mp h2
        obtain ⟨y1, _, he1, hi1⟩ := hq_Y1 q1 (hSk_ok q1 hq1).1 (hSk_ok q1 hq1).2.1 (hSk_ok q1 hq1).2.2
        obtain ⟨y2, _, he2, hi2⟩ := hq_Y1 q2 (hpz_ok q2 hq2).1 (hpz_ok q2 hq2).2.1 (hpz_ok q2 hq2).2.2
        rw [hi1, mem_singleton] at hy1; rw [hi2, mem_singleton] at hy2
        have hne : q1 ≠ q2 := fun h => disjoint_left.mp hFU.1 (h ▸ (mem_filter.mp hq2).2.1) (mem_filter.mp (mem_filter.mp hq1).1).2.1
        exact (hA.2 q1 (hSk_ok q1 hq1).1 q2 (hpz_ok q2 hq2).1 hne).1 (by rw [he1, he2, ← hy1, ← hy2])
      have hd_Ae : ∀ (Q0 : Assign), (∀ q ∈ Q0, q ∈ A ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty) → Disjoint (Q0.biUnion fun q => q.1 ∩ Y) Y_e := fun Q0 hQ0 =>
        disjoint_left.mpr fun y h1 h2 => by
          obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp h1; obtain ⟨y0, _, hqe, hi⟩ := hq_Y1 q (hQ0 q hq).1 (hQ0 q hq).2.1 (hQ0 q hq).2.2
          rw [hi, mem_singleton] at hyq; subst hyq
          exact (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h2).1)).2 (mem_image.mpr ⟨q, (hQ0 q hq).1, hqe⟩)
      have hd_AB : ∀ (Q0 : Assign) (T : ↑(Triples M)), (∀ q ∈ Q0, q ∈ A ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty) →
          Disjoint (Q0.biUnion fun q => q.1 ∩ Y) (if ws k ∈ T.1 then T.1 ∩ Y else ∅) := fun Q0 T hQ0 => by
        split_ifs with hwkT
        · exact disjoint_left.mpr fun y h1 h2 => by obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp h1; exact disjoint_left.mp (hpd_pair q.1 T (hA.1 q (hQ0 q hq).1).1 (hQ0 q hq).2.1 hwkT) hyq h2
        · exact disjoint_empty_right _
      have hd_eB : ∀ T : ↑(Triples M), Disjoint Y_e (if ws k ∈ T.1 then T.1 ∩ Y else ∅) := fun T => by
        split_ifs with hwkT
        · exact disjoint_left.mpr fun y h1 h2 => disjoint_left.mp (hpd_pair {ws k, y} T (mem_sdiff.mp (mem_nb.mp (mem_inter.mp h1).1)).1 (by simp) hwkT) (mem_inter.mpr ⟨by simp, (mem_inter.mp h1).2⟩) h2
        · exact disjoint_empty_right _
      have hd_12 : Disjoint Y_1 Y_2 := by
        dsimp only [Y_1, Y_2]; split_ifs with h1 h2
        · exact disjoint_left.mpr fun y hy1 hy2 => by
            have hne : B1.1 ≠ B2.1 := fun h => his_inj.ne (by decide : (1 : Fin 4) ≠ 2) (hB1c.symm.trans ((congrArg c (Subtype.ext h)).trans hB2c))
            have hlin := hlinM B1.1 (mem_filter.mp B1.2).1 B2.1 (mem_filter.mp B2.2).1 hne
            have hwy : ws k ≠ y := fun h => hwk_notY (h ▸ (mem_inter.mp hy1).2)
            have hc' := card_le_card (insert_subset (mem_inter.mpr ⟨h1, h2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hy1).1, (mem_inter.mp hy2).1⟩)))
            rw [card_pair hwy] at hc'; clear * - hlin hc'; omega
        · exact disjoint_empty_right _
        · exact disjoint_empty_left _
        · exact disjoint_empty_left _
      have hsubY : Y_s ∪ Y_p ∪ Y_e ∪ Y_1 ∪ Y_2 ⊆ Y :=
        union_subset (union_subset (union_subset (union_subset (biUnion_subset.mpr fun _ _ => inter_subset_right)
          (biUnion_subset.mpr fun _ _ => inter_subset_right)) inter_subset_right)
          (by dsimp only [Y_1]; split_ifs; exact inter_subset_right; exact empty_subset _))
          (by dsimp only [Y_2]; split_ifs; exact inter_subset_right; exact empty_subset _)
      have hc6 := (card_le_card hsubY).trans_eq hYcard
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd_AB Sk B2 hSk_ok, hd_AB pzSk B2 hpz_ok⟩, hd_eB B2⟩, hd_12⟩),
          card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd_AB Sk B1 hSk_ok, hd_AB pzSk B1 hpz_ok⟩, hd_eB B1⟩),
          card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_Ae Sk hSk_ok, hd_Ae pzSk hpz_ok⟩),
          card_union_of_disjoint hd_sp, hbi Sk hSk_ok, hbi pzSk hpz_ok, hpz k] at hc6
      have hB_Y : ∀ (Bi : ↑(Triples M)) (mi : Nat), x ∉ Bi.1 → (∀ u : Fin 5, bit mi u.1 = decide (ws u ∈ Bi.1)) →
          (if bit mi k.1 then 3 - pop5 mi else 0) ≤ (if ws k ∈ Bi.1 then Bi.1 ∩ Y else ∅).card := fun Bi mi hxBi hmi => by
        rw [hmi k]; by_cases hm : ws k ∈ Bi.1
        · simp only [hm, decide_true, ↓reduceIte]
          have hsub : Bi.1 ⊆ (Bi.1 ∩ Y) ∪ (Bi.1 ∩ W) := fun v hv => by
            rcases mem_union.mp (hun_V ▸ mem_univ v) with h1 | hW'
            · rcases mem_insert.mp h1 with rfl | hY'; exact (hxBi hv).elim; exact mem_union_left _ (mem_inter.mpr ⟨hv, hY'⟩)
            · exact mem_union_right _ (mem_inter.mpr ⟨hv, hW'⟩)
          have hpop : pop5 mi = (Bi.1 ∩ W).card := by
            have hcW : (Bi.1 ∩ W).card = (W.filter fun w => w ∈ Bi.1).card := by congr 1; ext v; simp [mem_inter, mem_filter, and_comm]
            have h0 : bit mi 0 = decide (ws 0 ∈ Bi.1) := hmi 0; have h1 : bit mi 1 = decide (ws 1 ∈ Bi.1) := hmi 1
            have h2 : bit mi 2 = decide (ws 2 ∈ Bi.1) := hmi 2; have h3 : bit mi 3 = decide (ws 3 ∈ Bi.1) := hmi 3
            have h4 : bit mi 4 = decide (ws 4 ∈ Bi.1) := hmi 4
            rw [hcW, sa0_filter_W hws_inj hWeq]; unfold pop5; rw [h0, h1, h2, h3, h4]
          have h3 : 3 ≤ Bi.1.card := (mem_filter.mp Bi.2).2
          have hu := (card_le_card hsub).trans (card_union_le _ _)
          clear * - h3 hpop hu; omega
        · simp [hm]
      have hxB1 : x ∉ B1.1 := fun h => disjoint_left.mp ((hA.1 _ hA1).2 B1 hB1c) h (by simp)
      have hxB2 : x ∉ B2.1 := fun h => disjoint_left.mp ((hA.1 _ hA2).2 B2 hB2c) h (by simp)
      have hu1 := hB_Y B1 m1 hxB1 hm1_bit; have hu2 := hB_Y B2 m2 hxB2 hm2_bit
      have hnw_k := hnw k; dsimp only [uYW, Y_e, Y_1, Y_2] at hc6 hu1 hu2 ⊢
      clear * - hc6 hu1 hu2 hnw_k; omega
    have hle_sl34 : k = 3 ∨ k = 4 → Sk.card ≤ sl34Cap := fun hk34 => by
      dsimp only [sl34Cap]; by_cases hc1 : csz c (is 3) = 1
      · rw [if_pos (beq_iff_eq.mpr hc1)]
        have hpd34 := hcsz3_34 hc1
        have hsp3 := residual_split hA (ws 3); have hsp4 := residual_split hA (ws 4)
        have hpz3_sub : (A.filter fun q => q.2 ∈ F4 ∧ ws 3 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty) ⊆ ai A (ws 3) := fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩
        have hpz4_sub : (A.filter fun q => q.2 ∈ F4 ∧ ws 4 ∈ q.1 ∧ (q.1 ∩ Y).Nonempty) ⊆ ai A (ws 4) := fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩
        have hp3_le : p3v ≤ ac A (ws 3) := by have h := card_le_card hpz3_sub; rw [hpz 3] at h; exact h
        have hp4_le : p4v ≤ ac A (ws 4) := by have h := card_le_card hpz4_sub; rw [hpz 4] at h; exact h
        have hSk_le : Sk.card + (match k.1 with | 0 => p0v | 1 => p1v | 2 => p2v | 3 => p3v | _ => p4v) ≤ ac A (ws k) := by
          have hc' := card_le_card (union_subset (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
            (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩) : Sk ∪ pzSk ⊆ ai A (ws k))
          rw [card_union_of_disjoint hd_Sp, hpz k] at hc'; exact hc'
        rcases hk34 with rfl | rfl
        · change Sk.card + p3v ≤ ac A (ws 3) at hSk_le; clear * - hpd34 hsp3 hsp4 hr3 hr4 hp3_le hp4_le hSk_le; omega
        · change Sk.card + p4v ≤ ac A (ws 4) at hSk_le; clear * - hpd34 hsp3 hsp4 hr3 hr4 hp3_le hp4_le hSk_le; omega
      · rw [if_neg (by simp [hc1])]
        have h6 := hle_freeY; clear * - h6; omega
    fin_cases k
    · dsimp only [cy0] at hle_ma hle_freeY ⊢; rw [minN_eq]; exact le_min hle_ma hle_freeY
    · dsimp only [cy1] at hle_ma hle_freeY ⊢; rw [minN_eq]; exact le_min hle_ma hle_freeY
    · dsimp only [cy2] at hle_ma hle_freeY ⊢; rw [minN_eq]; exact le_min hle_ma hle_freeY
    · dsimp only [cy3] at hle_ma hle_freeY ⊢; rw [minN_eq, minN_eq]; exact le_min (le_min hle_ma hle_freeY) (hle_sl34 (Or.inl rfl))
    · dsimp only [cy4] at hle_ma hle_freeY ⊢; rw [minN_eq, minN_eq]; exact le_min (le_min hle_ma hle_freeY) (hle_sl34 (Or.inr rfl))
  have hAWU_34_cap : (AWU_all.filter fun q => ws 3 ∈ q.1).card + (AWU_all.filter fun q => ws 4 ∈ q.1).card ≤ sl34Cap := by
    dsimp only [sl34Cap]; by_cases hc1 : csz c (is 3) = 1
    · rw [if_pos (beq_iff_eq.mpr hc1)]
      have hpd34 := hcsz3_34 hc1
      have hsp3 := residual_split hA (ws 3); have hsp4 := residual_split hA (ws 4)
      have hdisj_k : ∀ k : Fin 5, (AWU_all.filter fun q => ws k ∈ q.1).card +
          (match k.1 with | 0 => p0v | 1 => p1v | 2 => p2v | 3 => p3v | _ => p4v) ≤ ac A (ws k) := fun k => by
        let Sk := AWU_all.filter fun q => ws k ∈ q.1
        let pzSk := A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
        have hd : Disjoint Sk pzSk := disjoint_left.mpr fun q h1 h2 => disjoint_left.mp hFU.1 (mem_filter.mp h2).2.1 (mem_filter.mp (mem_filter.mp h1).1).2.1
        have hc' := card_le_card (union_subset (fun q hq => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
          (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩) : Sk ∪ pzSk ⊆ ai A (ws k))
        rw [card_union_of_disjoint hd, hpz k] at hc'; exact hc'
      have h3 : (AWU_all.filter fun q => ws 3 ∈ q.1).card + p3v ≤ ac A (ws 3) := hdisj_k 3
      have h4 : (AWU_all.filter fun q => ws 4 ∈ q.1).card + p4v ≤ ac A (ws 4) := hdisj_k 4
      clear * - hpd34 hsp3 hsp4 hr3 hr4 h3 h4; omega
    · rw [if_neg (by simp [hc1])]
      have h3 : (AWU_all.filter fun q => ws 3 ∈ q.1).card ≤ cy3 := hAWU_k_le 3
      have h4 : (AWU_all.filter fun q => ws 4 ∈ q.1).card ≤ cy4 := hAWU_k_le 4
      dsimp only [cy3, cy4] at h3 h4
      rw [minN_eq, minN_eq] at h3 h4; clear * - h3 h4; omega
  have hAWU_j_le : ∀ j : Fin 3, (AWU j).card ≤ aCapOf j.1 := fun j => by
    have h1W : ∀ q ∈ AWU j, (q.1 ∩ W).card = 1 := fun q hq => by
      obtain ⟨hqA, _, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hq
      obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp hw).1
      have hne : y ≠ w := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h ▸ (mem_inter.mp hw).2)
      have hyz : y = z := (show y = w ∨ y = z by simpa [hqe] using (mem_inter.mp hy).1).resolve_left hne
      rw [← hyz] at hqe
      have heq : q.1 ∩ W = {w} := by
        ext u; simp only [mem_inter, mem_singleton, hqe, mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun h => (disjoint_left.mp hdisj_YW (h ▸ (mem_inter.mp hy).2) h2).elim), fun h => ⟨Or.inl h, h ▸ (mem_inter.mp hw).2⟩⟩
      rw [heq, card_singleton]
    have hsumW : (AWU j).card = ∑ k : Fin 5, ((AWU j).filter fun q => ws k ∈ q.1).card := by
      have hinc := sum_inter_incidence (AWU j) Prod.fst W
      rw [sum_congr rfl h1W, sum_const, smul_eq_mul, mul_one, sa0_sum_W hws_inj hWeq] at hinc
      rw [sa0_sum_fin5]; exact hinc
    have hbit_k : ∀ k : Fin 5, ((AWU j).filter fun q => ws k ∈ q.1).card ≤
        b2n (Nat.blt 0 (match k.1 with | 0 => cy0 | 1 => cy1 | 2 => cy2 | 3 => cy3 | _ => cy4) &&
          !bit (buW m1 m2 k.1) j.1 && bit (match k.1 with | 0 => u0v | 1 => u1v | 2 => u2v | 3 => u3v | _ => u4v) j.1) := fun k => by
      by_cases he : ((AWU j).filter fun q => ws k ∈ q.1).card = 0
      · rw [he]; exact Nat.zero_le _
      · obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
        have hqW := (mem_filter.mp hq).1; have hwkq := (mem_filter.mp hq).2
        obtain ⟨hqA, hqc, _, ⟨y, hy⟩⟩ := mem_filter.mp hqW
        have hle1 : ((AWU j).filter fun q' => ws k ∈ q'.1).card ≤ 1 := by
          have hsub : ((AWU j).filter fun q' => ws k ∈ q'.1) ⊆ {q} := fun q' hq' => by
            rw [mem_singleton]; by_contra hne
            exact disjoint_left.mp ((hA.2 q' (mem_filter.mp (mem_filter.mp hq').1).1 q hqA hne).2
              ((mem_filter.mp (mem_filter.mp hq').1).2.1.trans hqc.symm)) (mem_filter.mp hq').2 hwkq
          exact (card_le_card hsub).trans (by simp)
        have hcy_pos : 0 < match k.1 with | 0 => cy0 | 1 => cy1 | 2 => cy2 | 3 => cy3 | _ => cy4 := by
          have h1 : 0 < (AWU_all.filter fun q' => ws k ∈ q'.1).card :=
            card_pos.mpr ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨hqA, by rw [hqc]; fin_cases j <;> simp [U3], (mem_filter.mp hqW).2.2⟩, hwkq⟩⟩
          exact lt_of_lt_of_le h1 (hAWU_k_le k)
        have hused : is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k) := mem_union_right _ (mem_pc.mpr ⟨q, hqA, hwkq, hqc⟩)
        have hwkW : ws k ∈ W := by rw [hWeq]; fin_cases k <;> simp
        have hwk_notY : ws k ∉ Y := fun h => disjoint_left.mp hdisj_YW h hwkW
        have hxq : x ∉ q.1 := fun hxin => by
          obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
          have hwkx : ws k ≠ x := fun h => hxW (h ▸ hwkW)
          have hxe : q.1 = {ws k, x} := by rw [hqe, (show x = ws k ∨ x = z by simpa [hqe] using hxin).resolve_left hwkx.symm]
          rcases (show y = ws k ∨ y = x by simpa [hxe] using (mem_inter.mp hy).1) with rfl | rfl
          · exact hwk_notY (mem_inter.mp hy).2
          · exact hxY (mem_inter.mp hy).2
        have hbu_f : bit (buW m1 m2 k.1) j.1 = false := by
          have hbu_bits := sa0_buW_bits m1 m2 k.1 k.isLt
          by_contra hb; have hbt := Bool.eq_true_of_not_eq_false hb
          fin_cases j
          · rcases hbu_bits.2.1 hbt with hk1 | hm1
            · have hk1' : k = 1 := Fin.ext hk1; subst hk1'
              have hqne : q ≠ ({x, ws 1}, is 1) := fun he => hxq (by rw [congrArg Prod.fst he]; simp)
              exact disjoint_left.mp ((hA.2 q hqA _ hA1 hqne).2 hqc) hwkq (by simp)
            · exact disjoint_left.mp ((hA.1 q hqA).2 B1 (hB1c.trans hqc.symm)) (of_decide_eq_true ((hm1_bit k).symm.trans hm1)) hwkq
          · rcases hbu_bits.2.2.1 hbt with hk2 | hm2
            · have hk2' : k = 2 := Fin.ext hk2; subst hk2'
              have hqne : q ≠ ({x, ws 2}, is 2) := fun he => hxq (by rw [congrArg Prod.fst he]; simp)
              exact disjoint_left.mp ((hA.2 q hqA _ hA2 hqne).2 hqc) hwkq (by simp)
            · exact disjoint_left.mp ((hA.1 q hqA).2 B2 (hB2c.trans hqc.symm)) (of_decide_eq_true ((hm2_bit k).symm.trans hm2)) hwkq
          · rcases hbu_bits.2.2.2 hbt with hk3 | hk4
            · have hk3' : k = 3 := Fin.ext hk3; subst hk3'
              exact disjoint_left.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) (by rw [hT0]; simp) hwkq
            · have hk4' : k = 4 := Fin.ext hk4; subst hk4'
              exact disjoint_left.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) (by rw [hT0]; simp) hwkq
        have hblt : Nat.blt 0 (match k.1 with | 0 => cy0 | 1 => cy1 | 2 => cy2 | 3 => cy3 | _ => cy4) = true := Nat.blt_eq.mpr hcy_pos
        rw [hu_bit k j, decide_eq_true hused, hbu_f, hblt]; exact hle1
    have h34_cap : ((AWU j).filter fun q => ws 3 ∈ q.1).card + ((AWU j).filter fun q => ws 4 ∈ q.1).card ≤ sl34Cap := by
      have hs3 : (AWU j).filter (fun q => ws 3 ∈ q.1) ⊆ AWU_all.filter fun q => ws 3 ∈ q.1 := fun q hq =>
        mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, by rw [(mem_filter.mp (mem_filter.mp hq).1).2.1]; fin_cases j <;> simp [U3], (mem_filter.mp (mem_filter.mp hq).1).2.2⟩, (mem_filter.mp hq).2⟩
      have hs4 : (AWU j).filter (fun q => ws 4 ∈ q.1) ⊆ AWU_all.filter fun q => ws 4 ∈ q.1 := fun q hq =>
        mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hq).1).1, by rw [(mem_filter.mp (mem_filter.mp hq).1).2.1]; fin_cases j <;> simp [U3], (mem_filter.mp (mem_filter.mp hq).1).2.2⟩, (mem_filter.mp hq).2⟩
      exact (Nat.add_le_add (card_le_card hs3) (card_le_card hs4)).trans hAWU_34_cap
    rw [sa0_sum_fin5] at hsumW
    have b0 : ((AWU j).filter fun q => ws 0 ∈ q.1).card ≤ b2n (Nat.blt 0 cy0 && !bit (buW m1 m2 0) j.1 && bit u0v j.1) := hbit_k 0
    have b1 : ((AWU j).filter fun q => ws 1 ∈ q.1).card ≤ b2n (Nat.blt 0 cy1 && !bit (buW m1 m2 1) j.1 && bit u1v j.1) := hbit_k 1
    have b2 : ((AWU j).filter fun q => ws 2 ∈ q.1).card ≤ b2n (Nat.blt 0 cy2 && !bit (buW m1 m2 2) j.1 && bit u2v j.1) := hbit_k 2
    have b3 : ((AWU j).filter fun q => ws 3 ∈ q.1).card ≤ b2n (Nat.blt 0 cy3 && !bit (buW m1 m2 3) j.1 && bit u3v j.1) := hbit_k 3
    have b4 : ((AWU j).filter fun q => ws 4 ∈ q.1).card ≤ b2n (Nat.blt 0 cy4 && !bit (buW m1 m2 4) j.1 && bit u4v j.1) := hbit_k 4
    dsimp only [aCapOf]; rw [minN_eq]
    clear * - hsumW b0 b1 b2 b3 b4 h34_cap; omega
  have hAWU_sA : (AWU 0).card + (AWU 1).card + (AWU 2).card ≤ sA := by
    have h1W : ∀ q ∈ AWU_all, (q.1 ∩ W).card = 1 := fun q hq => by
      obtain ⟨hqA, _, ⟨w, hw⟩, ⟨y, hy⟩⟩ := mem_filter.mp hq
      obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp hw).1
      have hne : y ≠ w := fun h => disjoint_left.mp hdisj_YW (mem_inter.mp hy).2 (h ▸ (mem_inter.mp hw).2)
      have hyz : y = z := (show y = w ∨ y = z by simpa [hqe] using (mem_inter.mp hy).1).resolve_left hne
      rw [← hyz] at hqe
      have heq : q.1 ∩ W = {w} := by
        ext u; simp only [mem_inter, mem_singleton, hqe, mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun h => (disjoint_left.mp hdisj_YW (h ▸ (mem_inter.mp hy).2) h2).elim), fun h => ⟨Or.inl h, h ▸ (mem_inter.mp hw).2⟩⟩
      rw [heq, card_singleton]
    have hsumW : AWU_all.card = ∑ k : Fin 5, (AWU_all.filter fun q => ws k ∈ q.1).card := by
      have hinc := sum_inter_incidence AWU_all Prod.fst W
      rw [sum_congr rfl h1W, sum_const, smul_eq_mul, mul_one, sa0_sum_W hws_inj hWeq] at hinc
      rw [sa0_sum_fin5]; exact hinc
    rw [sa0_sum_fin5] at hsumW
    have k0 : (AWU_all.filter fun q => ws 0 ∈ q.1).card ≤ cy0 := hAWU_k_le 0
    have k1 : (AWU_all.filter fun q => ws 1 ∈ q.1).card ≤ cy1 := hAWU_k_le 1
    have k2 : (AWU_all.filter fun q => ws 2 ∈ q.1).card ≤ cy2 := hAWU_k_le 2
    have k3 : (AWU_all.filter fun q => ws 3 ∈ q.1).card ≤ cy3 := hAWU_k_le 3
    have k4 : (AWU_all.filter fun q => ws 4 ∈ q.1).card ≤ cy4 := hAWU_k_le 4
    have a0 : (AWU 0).card ≤ aCapOf 0 := hAWU_j_le 0
    have a1 : (AWU 1).card ≤ aCapOf 1 := hAWU_j_le 1
    have a2 : (AWU 2).card ≤ aCapOf 2 := hAWU_j_le 2
    dsimp only [sA, sl012, sl34]; rw [minN_eq, minN_eq]
    clear * - hAWU_all_eq hsumW k0 k1 k2 k3 k4 hAWU_34_cap a0 a1 a2; omega
  have hrdeg_Y_ge : 6 + eRYW ≤ ∑ y ∈ Y, rdeg M A y := by
    have hpt : ∀ y ∈ Y, 1 + (nb (remaining M A) y ∩ W).card ≤ rdeg M A y := fun y hyY => by
      have hnb := nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1) y
      have hxin : x ∈ nb (remaining M A) y := by rw [mem_nb, Finset.pair_comm]; exact mem_nb.mp (hYeq ▸ hyY)
      have hc' := card_le_card (insert_subset hxin inter_subset_left : insert x (nb (remaining M A) y ∩ W) ⊆ nb (remaining M A) y)
      rw [card_insert_of_notMem (fun h => hxW (mem_inter.mp h).2), hnb] at hc'; change (nb (remaining M A) y ∩ W).card + 1 ≤ rdeg M A y at hc'; omega
    have hsum_nb : ∑ y ∈ Y, (nb (remaining M A) y ∩ W).card = ∑ k : Fin 5, (nb (remaining M A) (ws k) ∩ Y).card := by
      have hL1 : ∑ y ∈ Y, (nb (remaining M A) y ∩ W).card = ∑ y ∈ Y, ∑ w ∈ W, if ({y, w} : B) ∈ remaining M A then 1 else 0 :=
        sum_congr rfl fun y _ => by rw [← sum_filter, card_eq_sum_ones]; congr 1; ext w; simp [mem_inter, mem_filter, mem_nb, and_comm]
      have hR1 : ∑ w ∈ W, (nb (remaining M A) w ∩ Y).card = ∑ w ∈ W, ∑ y ∈ Y, if ({y, w} : B) ∈ remaining M A then 1 else 0 :=
        sum_congr rfl fun w _ => by rw [← sum_filter, card_eq_sum_ones]; congr 1; ext y; simp [mem_inter, mem_filter, mem_nb, Finset.pair_comm, and_comm]
      rw [hL1, sum_comm, ← hR1, sa0_sum_W hws_inj hWeq, sa0_sum_fin5]
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_const, smul_eq_mul, hYcard, mul_one, hsum_nb, sa0_sum_fin5] at hsum
    have n0 : nw0 ≤ (nb (remaining M A) (ws 0) ∩ Y).card := hnw 0
    have n1 : nw1 ≤ (nb (remaining M A) (ws 1) ∩ Y).card := hnw 1
    have n2 : nw2 ≤ (nb (remaining M A) (ws 2) ∩ Y).card := hnw 2
    have n3 : nw3 ≤ (nb (remaining M A) (ws 3) ∩ Y).card := hnw 3
    have n4 : nw4 ≤ (nb (remaining M A) (ws 4) ∩ Y).card := hnw 4
    dsimp only [eRYW]; clear * - hsum n0 n1 n2 n3 n4; omega
  have hac_F4_eq : ∑ y ∈ Y, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card = P := by
    let AF4Y := A.filter fun q => q.2 ∈ F4 ∧ (q.1 ∩ Y).Nonempty
    have hq_W1 : ∀ q ∈ AF4Y, (q.1 ∩ W).card = 1 ∧ (q.1 ∩ Y).card = 1 := fun q hq => by
      obtain ⟨hqA, hqF, ⟨y, hy⟩⟩ := mem_filter.mp hq
      obtain ⟨z, hzy, hqe⟩ := ends (pair2 (hA.1 q hqA).1) (mem_inter.mp hy).1
      have hzY : z ∉ Y := fun hzY => hnoAY q hqA hqF (by rw [hqe]; intro u hu; rcases (show u = y ∨ u = z by simpa using hu) with rfl | rfl; exact (mem_inter.mp hy).2; exact hzY)
      have hzx : z ≠ x := fun h => hno_xY y (mem_inter.mp hy).2 q hqA ⟨h ▸ hqe ▸ by simp, (mem_inter.mp hy).1⟩
      have hzW : z ∈ W := by
        rcases mem_union.mp (hun_V ▸ mem_univ z) with h1 | hW'
        · rcases mem_insert.mp h1 with rfl | hY'; exact (hzx rfl).elim; exact (hzY hY').elim
        · exact hW'
      have heW : q.1 ∩ W = {z} := by
        ext u; simp only [mem_inter, mem_singleton, hqe, mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => (disjoint_left.mp hdisj_YW (h ▸ (mem_inter.mp hy).2) h2).elim) id, fun h => ⟨Or.inr h, h ▸ hzW⟩⟩
      have heY : q.1 ∩ Y = {y} := by
        ext u; simp only [mem_inter, mem_singleton, hqe, mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun h => (hzY (h ▸ h2)).elim), fun h => ⟨Or.inl h, h ▸ (mem_inter.mp hy).2⟩⟩
      rw [heW, heY, card_singleton, card_singleton]; exact ⟨rfl, rfl⟩
    have hY_inc := sum_inter_incidence AF4Y Prod.fst Y
    have hW_inc := sum_inter_incidence AF4Y Prod.fst W
    rw [sum_congr rfl (fun q hq => (hq_W1 q hq).2), sum_const, smul_eq_mul, mul_one] at hY_inc
    rw [sum_congr rfl (fun q hq => (hq_W1 q hq).1), sum_const, smul_eq_mul, mul_one, sa0_sum_W hws_inj hWeq] at hW_inc
    have hY_eq : ∑ y ∈ Y, (AF4Y.filter fun q => y ∈ q.1).card = ∑ y ∈ Y, (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card :=
      sum_congr rfl fun y hy => by congr 1; ext q; simp only [AF4Y, mem_filter]; exact ⟨fun ⟨⟨a, b, _⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b, ⟨y, mem_inter.mpr ⟨c, hy⟩⟩⟩, c⟩⟩
    have hW_eq : ∀ k : Fin 5, (AF4Y.filter fun q => ws k ∈ q.1).card = match k.1 with | 0 => p0v | 1 => p1v | 2 => p2v | 3 => p3v | _ => p4v := fun k => by
      rw [← hpz k]; congr 1; ext q; simp only [AF4Y, F4, mem_filter]; exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, d, c⟩, fun ⟨a, b, d, c⟩ => ⟨⟨a, b, c⟩, d⟩⟩
    rw [← hY_eq, ← hY_inc, hW_inc, hW_eq 0, hW_eq 1, hW_eq 2, hW_eq 3, hW_eq 4]; rfl
  have hac_Y_split : ∀ y ∈ Y, ac A y = (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card + (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := fun y _ => by
    have hd : Disjoint (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1) (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1) :=
      disjoint_left.mpr fun q h1 h2 => disjoint_left.mp hFU.1 (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
    have hu : (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1) ∪ (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1) = ai A y := by
      ext q; simp only [ai, mem_union, mem_filter]; constructor
      · rintro (⟨h1, _, h3⟩ | ⟨h1, _, h3⟩) <;> exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; rcases mem_union.mp (hFU.2.1.symm ▸ mem_univ q.2) with hf | hu'; exact Or.inl ⟨h1, hf, h3⟩; exact Or.inr ⟨h1, hu', h3⟩
    rw [← card_union_of_disjoint hd, hu]; rfl
  have hpd_Y_ge : 6 + eRYW + P + (∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card) ≤ ∑ y ∈ Y, pd M y := by
    have hsp : ∑ y ∈ Y, pd M y = (∑ y ∈ Y, rdeg M A y) + ∑ y ∈ Y, ac A y := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => (residual_split hA y).symm
    have hac : ∑ y ∈ Y, ac A y = P + ∑ y ∈ Y, (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := by
      rw [sum_congr rfl hac_Y_split, sum_add_distrib, hac_F4_eq]
    rw [hsp, hac]; clear * - hrdeg_Y_ge; omega
  have hhb_bound : ((B1.1 ∩ Y).card + (B2.1 ∩ Y).card + tY_ext 0 + tY_ext 1 + tY_ext 2) +
      ((Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card + (Y.filter fun y => is 3 ∈ used c A y).card) ≤ hb0 := by
    have hpt : ∀ y ∈ Y, rdeg M A y + 2 * (used c A y ∩ U3).card ≤ 3 + (A.filter fun q => q.2 ∈ F4 ∧ y ∈ q.1).card + (A.filter fun q => q.2 ∈ U3 ∧ y ∈ q.1).card := fun y hyY => by
      have hdb := d_bound hM y; have hsp := residual_split hA y; have huc := used_card hc hA y
      have hpart_u : (used c A y).card = 4 + (used c A y ∩ U3).card := by
        have hd : Disjoint (used c A y ∩ F4) (used c A y ∩ U3) :=
          disjoint_left.mpr fun j h1 h2 => disjoint_left.mp hFU.1 (mem_inter.mp h1).2 (mem_inter.mp h2).2
        have hu : (used c A y ∩ F4) ∪ (used c A y ∩ U3) = used c A y := by
          ext j; simp only [mem_union, mem_inter]
          exact ⟨fun h => h.elim And.left And.left, fun hj => by rcases mem_union.mp (hFU.2.1.symm ▸ mem_univ j) with hf | hu'; exact Or.inl ⟨hj, hf⟩; exact Or.inr ⟨hj, hu'⟩⟩
        have hF4y : used c A y ∩ F4 = F4 := inter_eq_right.mpr (hF4_sub_Y y hyY)
        calc (used c A y).card = ((used c A y ∩ F4) ∪ (used c A y ∩ U3)).card := by rw [hu]
          _ = (used c A y ∩ F4).card + (used c A y ∩ U3).card := card_union_of_disjoint hd
          _ = 4 + (used c A y ∩ U3).card := by rw [hF4y, hF4c]
      have hac := hac_Y_split y hyY
      clear * - hdb hsp huc hpart_u hac; omega
    have hsum_u3 : ∑ y ∈ Y, (used c A y ∩ U3).card =
        (Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card + (Y.filter fun y => is 3 ∈ used c A y).card := by
      calc ∑ y ∈ Y, (used c A y ∩ U3).card
          = ∑ y ∈ Y, ∑ j ∈ U3, if j ∈ used c A y then 1 else 0 := sum_congr rfl fun y _ => by
              rw [← sum_filter, card_eq_sum_ones]; congr 1; ext j; simp [mem_inter, mem_filter, and_comm]
        _ = ∑ j ∈ U3, ∑ y ∈ Y, if j ∈ used c A y then 1 else 0 := sum_comm
        _ = ∑ j ∈ U3, (Y.filter fun y => j ∈ used c A y).card := sum_congr rfl fun j _ => by rw [← sum_filter, card_eq_sum_ones]
        _ = _ := by
              rw [sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
                  sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]; omega
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hYcard, hac_F4_eq, hsum_u3, hsum_acU3] at hsum
    have c0 : (Y.filter fun y => is 1 ∈ used c A y).card = (B1.1 ∩ Y).card + tY_ext 0 + (AWU 0).card + 2 * (AYU 0).card := hcov_eq 0
    have c1 : (Y.filter fun y => is 2 ∈ used c A y).card = (B2.1 ∩ Y).card + tY_ext 1 + (AWU 1).card + 2 * (AYU 1).card := hcov_eq 1
    have c2 : (Y.filter fun y => is 3 ∈ used c A y).card = 0 + tY_ext 2 + (AWU 2).card + 2 * (AYU 2).card := hcov_eq 2
    dsimp only [hb0]
    clear * - hsum hrdeg_Y_ge c0 c1 c2; omega
  have h100_bd : 40 + eRYW + (∑ k : Fin 5, (rdeg M A (ws k) + (used c A (ws k)).card)) +
      ((Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card + (Y.filter fun y => is 3 ∈ used c A y).card) ≤ 100 := by
    have h100 := sum_rdeg_add_used_le_100 hL hM hc hA
    rw [← sum_add_distrib] at h100
    have hdisj_xYW : Disjoint (insert x Y) W := disjoint_insert_left.mpr ⟨hxW, hdisj_YW⟩
    have hsplit : ∑ v : V, (rdeg M A v + (used c A v).card) =
        (rdeg M A x + (used c A x).card) + (∑ y ∈ Y, rdeg M A y) + (∑ y ∈ Y, (used c A y).card) +
        (∑ k : Fin 5, (rdeg M A (ws k) + (used c A (ws k)).card)) := by
      have h1 : ∑ v : V, (rdeg M A v + (used c A v).card) =
          (∑ v ∈ insert x Y, (rdeg M A v + (used c A v).card)) + ∑ w ∈ W, (rdeg M A w + (used c A w).card) := by
        rw [← sum_union hdisj_xYW, hun_V]
      rw [h1, sum_insert hxY, sum_add_distrib, sa0_sum_W hws_inj hWeq]
      have h5 : ∑ k : Fin 5, (rdeg M A (ws k) + (used c A (ws k)).card) =
          (rdeg M A (ws 0) + (used c A (ws 0)).card) + (rdeg M A (ws 1) + (used c A (ws 1)).card) +
          (rdeg M A (ws 2) + (used c A (ws 2)).card) + (rdeg M A (ws 3) + (used c A (ws 3)).card) +
          (rdeg M A (ws 4) + (used c A (ws 4)).card) := sa0_sum_fin5 _
      rw [h5]; omega
    have hux4 : (used c A x).card = 4 := by rw [used_card hc hA x, htdx, hacx]
    have huY_sum : ∑ y ∈ Y, (used c A y).card = 24 +
        ((Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card + (Y.filter fun y => is 3 ∈ used c A y).card) := by
      have hpt : ∀ y ∈ Y, (used c A y).card = 4 + (used c A y ∩ U3).card := fun y hyY => by
        have hd : Disjoint (used c A y ∩ F4) (used c A y ∩ U3) :=
          disjoint_left.mpr fun j h1 h2 => disjoint_left.mp hFU.1 (mem_inter.mp h1).2 (mem_inter.mp h2).2
        have hu : (used c A y ∩ F4) ∪ (used c A y ∩ U3) = used c A y := by
          ext j; simp only [mem_union, mem_inter]
          exact ⟨fun h => h.elim And.left And.left, fun hj => by rcases mem_union.mp (hFU.2.1.symm ▸ mem_univ j) with hf | hu'; exact Or.inl ⟨hj, hf⟩; exact Or.inr ⟨hj, hu'⟩⟩
        calc (used c A y).card = ((used c A y ∩ F4) ∪ (used c A y ∩ U3)).card := by rw [hu]
          _ = (used c A y ∩ F4).card + (used c A y ∩ U3).card := card_union_of_disjoint hd
          _ = 4 + (used c A y ∩ U3).card := by rw [inter_eq_right.mpr (hF4_sub_Y y hyY), hF4c]
      have hsum_u3 : ∑ y ∈ Y, (used c A y ∩ U3).card =
          (Y.filter fun y => is 1 ∈ used c A y).card + (Y.filter fun y => is 2 ∈ used c A y).card + (Y.filter fun y => is 3 ∈ used c A y).card := by
        calc ∑ y ∈ Y, (used c A y ∩ U3).card
            = ∑ y ∈ Y, ∑ j ∈ U3, if j ∈ used c A y then 1 else 0 := sum_congr rfl fun y _ => by
                rw [← sum_filter, card_eq_sum_ones]; congr 1; ext j; simp [mem_inter, mem_filter, and_comm]
          _ = ∑ j ∈ U3, ∑ y ∈ Y, if j ∈ used c A y then 1 else 0 := sum_comm
          _ = ∑ j ∈ U3, (Y.filter fun y => j ∈ used c A y).card := sum_congr rfl fun j _ => by rw [← sum_filter, card_eq_sum_ones]
          _ = _ := by
                rw [sum_insert (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
                    sum_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]; omega
      rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, hYcard, hsum_u3]
    clear * - h100 hsplit hrx hux4 hrdeg_Y_ge huY_sum; omega
  exact ⟨hcov_eq, hsum_acU3, hAWU_j_le, hAWU_sA, hpd_Y_ge, hhb_bound, h100_bd⟩
set_option maxHeartbeats 600000 in
lemma subA0_minExRu {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {ws : Fin 5 → V} {is : Fin 4 → I}
    {m1 m2 ew u0 u1 u2 u3 u4 : Nat}
    (hew_bit : ∀ a b : Fin 5, a ≠ b → bit ew (edgeIdx a.1 b.1) = decide (({ws a, ws b} : B) ∈ remaining M A))
    (hu_bit : ∀ k : Fin 5, ∀ j : Fin 3,
      bit (match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4) j.1 =
      decide (is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k)))
    (hu_sub : ∀ k : Fin 5, sub3 (buW m1 m2 k.1) (match k.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4) = true)
    (hu_lt : u0 < 8 ∧ u1 < 8 ∧ u2 < 8 ∧ u3 < 8 ∧ u4 < 8) :
    let bu0 := buW m1 m2 0; let bu1 := buW m1 m2 1; let bu2 := buW m1 m2 2; let bu3 := buW m1 m2 3; let bu4 := buW m1 m2 4
    minExRu ew bu0 bu1 bu2 bu3 bu4 ≤
      (pop3 u0 - pop3 bu0) + (pop3 u1 - pop3 bu1) + (pop3 u2 - pop3 bu2) + (pop3 u3 - pop3 bu3) + (pop3 u4 - pop3 bu4) := by
  intro bu0 bu1 bu2 bu3 bu4
  have hbu_lt : ∀ k : Fin 5, buW m1 m2 k.1 < 8 := fun k => buW_lt8 m1 m2 k.1
  have hedge : ∀ (a b : Fin 5), a ≠ b →
      let ua := match a.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
      let ub := match b.1 with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | _ => u4
      (if bit ew (edgeIdx a.1 b.1) then 3 - pop3 (or3 (buW m1 m2 a.1) (buW m1 m2 b.1)) else 0) ≤
        (pop3 ua - pop3 (buW m1 m2 a.1)) + (pop3 ub - pop3 (buW m1 m2 b.1)) := fun a b hab => by
    intro ua ub
    by_cases he : bit ew (edgeIdx a.1 b.1) = true
    · rw [if_pos he]
      have hrem : ({ws a, ws b} : B) ∈ remaining M A := of_decide_eq_true ((hew_bit a b hab).symm.trans he)
      have hun := no_add hA hmin hrem
      have hor_lt : or3 (buW m1 m2 a.1) (buW m1 m2 b.1) < 8 := (sa0_bit_mk3 _ _ _).1
      have hua_lt : ua < 8 := by fin_cases a; exact hu_lt.1; exact hu_lt.2.1; exact hu_lt.2.2.1; exact hu_lt.2.2.2.1; exact hu_lt.2.2.2.2
      have hub_lt : ub < 8 := by fin_cases b; exact hu_lt.1; exact hu_lt.2.1; exact hu_lt.2.2.1; exact hu_lt.2.2.2.1; exact hu_lt.2.2.2.2
      have hba_le : pop3 (buW m1 m2 a.1) ≤ pop3 ua := pop3_mono (hbu_lt a) hua_lt (hu_sub a)
      have hbb_le : pop3 (buW m1 m2 b.1) ≤ pop3 ub := pop3_mono (hbu_lt b) hub_lt (hu_sub b)
      have hcov : ∀ j : Fin 3, bit ua j.1 = true ∨ bit ub j.1 = true := fun j => by
        have hm := mem_union.mp (hun ▸ mem_univ (is ⟨j.1 + 1, by omega⟩))
        rcases hm with ha' | hb'
        · left; exact (hu_bit a j).trans (decide_eq_true ha')
        · right; exact (hu_bit b j).trans (decide_eq_true hb')
      have hbit_or : ∀ x y : Nat, ∀ j : Fin 3, bit (or3 x y) j.1 = (bit x j.1 || bit y j.1) := fun x y j => by
        unfold or3; have hb := sa0_bit_mk3 (bit x 0 || bit y 0) (bit x 1 || bit y 1) (bit x 2 || bit y 2)
        fin_cases j; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2
      have hbit_le : ∀ j : Fin 3, 1 + b2n (bit (buW m1 m2 a.1) j.1) + b2n (bit (buW m1 m2 b.1) j.1) ≤
          b2n (bit (or3 (buW m1 m2 a.1) (buW m1 m2 b.1)) j.1) + b2n (bit ua j.1) + b2n (bit ub j.1) := fun j => by
        rw [hbit_or]; have hc := hcov j
        have hsa : bit (buW m1 m2 a.1) j.1 = true → bit ua j.1 = true := fun h => by
          have hs := hu_sub a; unfold sub3 at hs; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
          fin_cases j
          · exact hs.1.1.resolve_left (by simp [h])
          · exact hs.1.2.resolve_left (by simp [h])
          · exact hs.2.resolve_left (by simp [h])
        have hsb : bit (buW m1 m2 b.1) j.1 = true → bit ub j.1 = true := fun h => by
          have hs := hu_sub b; unfold sub3 at hs; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hs
          fin_cases j
          · exact hs.1.1.resolve_left (by simp [h])
          · exact hs.1.2.resolve_left (by simp [h])
          · exact hs.2.resolve_left (by simp [h])
        cases h1 : bit (buW m1 m2 a.1) j.1 <;> cases h2 : bit (buW m1 m2 b.1) j.1 <;>
          cases h3 : bit ua j.1 <;> cases h4 : bit ub j.1 <;> simp_all [b2n]
      rw [pop3_eq _ hua_lt, pop3_eq _ (hbu_lt a)] at hba_le
      rw [pop3_eq _ hub_lt, pop3_eq _ (hbu_lt b)] at hbb_le
      rw [pop3_eq _ hor_lt, pop3_eq _ hua_lt, pop3_eq _ hub_lt, pop3_eq _ (hbu_lt a), pop3_eq _ (hbu_lt b)]
      have j0 := hbit_le 0; have j1 := hbit_le 1; have j2 := hbit_le 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at j0 j1 j2
      clear * - hba_le hbb_le j0 j1 j2; omega
    · rw [if_neg he]; exact Nat.zero_le _
  have e0 : (if bit ew 0 then 3 - pop3 (or3 bu0 bu1) else 0) ≤ (pop3 u0 - pop3 bu0) + (pop3 u1 - pop3 bu1) := hedge 0 1 (by decide)
  have e1 : (if bit ew 1 then 3 - pop3 (or3 bu0 bu2) else 0) ≤ (pop3 u0 - pop3 bu0) + (pop3 u2 - pop3 bu2) := hedge 0 2 (by decide)
  have e2 : (if bit ew 2 then 3 - pop3 (or3 bu0 bu3) else 0) ≤ (pop3 u0 - pop3 bu0) + (pop3 u3 - pop3 bu3) := hedge 0 3 (by decide)
  have e3 : (if bit ew 3 then 3 - pop3 (or3 bu0 bu4) else 0) ≤ (pop3 u0 - pop3 bu0) + (pop3 u4 - pop3 bu4) := hedge 0 4 (by decide)
  have e4 : (if bit ew 4 then 3 - pop3 (or3 bu1 bu2) else 0) ≤ (pop3 u1 - pop3 bu1) + (pop3 u2 - pop3 bu2) := hedge 1 2 (by decide)
  have e5 : (if bit ew 5 then 3 - pop3 (or3 bu1 bu3) else 0) ≤ (pop3 u1 - pop3 bu1) + (pop3 u3 - pop3 bu3) := hedge 1 3 (by decide)
  have e6 : (if bit ew 6 then 3 - pop3 (or3 bu1 bu4) else 0) ≤ (pop3 u1 - pop3 bu1) + (pop3 u4 - pop3 bu4) := hedge 1 4 (by decide)
  have e7 : (if bit ew 7 then 3 - pop3 (or3 bu2 bu3) else 0) ≤ (pop3 u2 - pop3 bu2) + (pop3 u3 - pop3 bu3) := hedge 2 3 (by decide)
  have e8 : (if bit ew 8 then 3 - pop3 (or3 bu2 bu4) else 0) ≤ (pop3 u2 - pop3 bu2) + (pop3 u4 - pop3 bu4) := hedge 2 4 (by decide)
  exact minExRu_sound
    (fun h => by rw [if_pos h] at e0; exact e0) (fun h => by rw [if_pos h] at e1; exact e1)
    (fun h => by rw [if_pos h] at e2; exact e2) (fun h => by rw [if_pos h] at e3; exact e3)
    (fun h => by rw [if_pos h] at e4; exact e4) (fun h => by rw [if_pos h] at e5; exact e5)
    (fun h => by rw [if_pos h] at e6; exact e6) (fun h => by rw [if_pos h] at e7; exact e7)
    (fun h => by rw [if_pos h] at e8; exact e8)
set_option maxHeartbeats 600000 in
lemma subA0_tdF_bound {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {x : V} {ws : Fin 5 → V} (hws_inj : Function.Injective ws)
    {is : Fin 4 → I} (his_inj : Function.Injective is)
    {Y W : B} (hWeq : W = {ws 0, ws 1, ws 2, ws 3, ws 4}) (hdisj_YW : Disjoint Y W) (hxY : x ∉ Y) (hxW : x ∉ W)
    {p0 : Entry} (hp0_eq : p0 = ({x, ws 0}, is 0)) (hux : used c A x = {is 0, is 1, is 2, is 3})
    (hf0x : ∃ f0 : I, f0 ∉ used c A x ∧ f0 ∉ used c A (ws 0))
    (hA0 : (({x, ws 0} : B), is 0) ∈ A) (hA1 : (({x, ws 1} : B), is 1) ∈ A) (hA2 : (({x, ws 2} : B), is 2) ∈ A)
    {B1 B2 T0 : ↑(Triples M)} (hT0 : T0.1 = {x, ws 3, ws 4}) (hT0c : c T0 = is 3)
    (hB1c : c B1 = is 1) (hB2c : c B2 = is 2)
    {m1 m2 : Nat}
    (hm1_bit : ∀ k : Fin 5, bit m1 k.1 = decide (ws k ∈ B1.1))
    (hm2_bit : ∀ k : Fin 5, bit m2 k.1 = decide (ws k ∈ B2.1))
    (k : Fin 5) {rd ac3v maV pV qdV uV : Nat}
    (hrd : rd ≤ rdeg M A (ws k)) (hac3 : ac3v ≤ ac A (ws k)) (hma : ac A (ws k) ≤ maV)
    (hpV : pV = (A.filter fun q => q.2 ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty).card)
    (hqd : qdV ≤ (M.filter fun b => b.card = 4 ∧ ws k ∈ b).card)
    (hu_bit : ∀ j : Fin 3, bit uV j.1 = decide (is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k))) :
    let ba := if Nat.blt k.1 3 then 1 else 0
    let mxTd := (11 - rd - ac3v - qdV) / 2
    let extraU := pop3 (diff3 uV (buW m1 m2 k.1))
    let maxAU := minN extraU (maV - ba - pV)
    let tdFv := mxTd - (td0W m1 m2 k.1 + (extraU - maxAU))
    ((Triples M).attach.filter fun T => c T ∈ a1a0_F4 M c A x p0 ∧ ws k ∈ T.1).card ≤
      (if k.1 = 0 then minN 2 tdFv else tdFv) := by
  intro ba mxTd extraU maxAU tdFv
  have hFU := sa0_F4_eq_insert his_inj hp0_eq hux
  let F4 := a1a0_F4 M c A x p0
  let U3 : Finset I := {is 1, is 2, is 3}
  have hwkW : ws k ∈ W := by rw [hWeq]; fin_cases k <;> simp
  have hwkx : ws k ≠ x := fun h => hxW (h ▸ hwkW)
  have hwk_notY : ws k ∉ Y := fun h => disjoint_left.mp hdisj_YW h hwkW
  have hdb := sa0_d_bound_quad hM (ws k)
  have hsp := residual_split hA (ws k)
  have htd_le_mx : td M (ws k) ≤ mxTd := by dsimp only [mxTd]; clear * - hdb hsp hrd hac3 hqd; omega
  let TF4 := (Triples M).attach.filter fun T => c T ∈ F4 ∧ ws k ∈ T.1
  let TU3 := (Triples M).attach.filter fun T => c T ∈ U3 ∧ ws k ∈ T.1
  have htd_split : TF4.card + TU3.card = td M (ws k) := by
    have hd : Disjoint TF4 TU3 := disjoint_left.mpr fun T h1 h2 => disjoint_left.mp hFU.1 (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
    have hu : TF4 ∪ TU3 = ti (M := M) (ws k) := by
      ext T; simp only [TF4, TU3, ti, mem_union, mem_filter, mem_attach, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h; rcases mem_union.mp (hFU.2.1.symm ▸ mem_univ (c T)) with hf | hu'; exact Or.inl ⟨hf, h⟩; exact Or.inr ⟨hu', h⟩
    rw [← card_union_of_disjoint hd, hu, ti_card]
  have hTU3_ge : td0W m1 m2 k.1 + (extraU - maxAU) ≤ TU3.card := by
    have hinj : Set.InjOn c (TU3 : Set ↑(Triples M)) := fun T1 h1 T2 h2 heq => by
      by_contra hne
      exact hc T1 T2 hne ⟨ws k, mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩⟩ heq
    have hcard_im : TU3.card = (TU3.image c).card := (card_image_of_injOn hinj).symm
    let Cbase := (univ : Finset (Fin 3)).filter fun j =>
      ws k ∈ (match j.1 with | 0 => B1 | 1 => B2 | _ => T0).1
    let Cext := (univ : Finset (Fin 3)).filter fun j =>
      bit (diff3 uV (buW m1 m2 k.1)) j.1 = true
    have hCbase_card : Cbase.card = td0W m1 m2 k.1 := by
      have hsum : Cbase.card = ∑ j : Fin 3, if ws k ∈ (match j.1 with | 0 => B1 | 1 => B2 | _ => T0).1 then 1 else 0 := by
        rw [← sum_filter, card_eq_sum_ones]
      rw [hsum, Fin.sum_univ_three]
      have h1 : (if ws k ∈ B1.1 then 1 else 0) = b2n (bit m1 k.1) := by rw [hm1_bit k]; by_cases h : ws k ∈ B1.1 <;> simp [b2n, h]
      have h2 : (if ws k ∈ B2.1 then 1 else 0) = b2n (bit m2 k.1) := by rw [hm2_bit k]; by_cases h : ws k ∈ B2.1 <;> simp [b2n, h]
      have h3 : (if ws k ∈ T0.1 then 1 else 0) = if Nat.ble 3 k.1 then 1 else 0 := by
        rw [hT0]; fin_cases k
        · have h0x : ws 0 ≠ x := hwkx; simp [h0x, hws_inj.ne (by decide : (0 : Fin 5) ≠ 3), hws_inj.ne (by decide : (0 : Fin 5) ≠ 4)]
        · have h1x : ws 1 ≠ x := hwkx; simp [h1x, hws_inj.ne (by decide : (1 : Fin 5) ≠ 3), hws_inj.ne (by decide : (1 : Fin 5) ≠ 4)]
        · have h2x : ws 2 ≠ x := hwkx; simp [h2x, hws_inj.ne (by decide : (2 : Fin 5) ≠ 3), hws_inj.ne (by decide : (2 : Fin 5) ≠ 4)]
        · simp
        · simp
      unfold td0W; change (if ws k ∈ B1.1 then 1 else 0) + (if ws k ∈ B2.1 then 1 else 0) + (if ws k ∈ T0.1 then 1 else 0) = _
      rw [h1, h2, h3]; omega
    have hCext_card : Cext.card = extraU := by
      have hsum : Cext.card = ∑ j : Fin 3, if bit (diff3 uV (buW m1 m2 k.1)) j.1 = true then 1 else 0 := by
        rw [← sum_filter, card_eq_sum_ones]
      rw [hsum, Fin.sum_univ_three]
      dsimp only [extraU]
      have hd_lt : diff3 uV (buW m1 m2 k.1) < 8 := (sa0_bit_mk3 _ _ _).1
      rw [pop3_eq _ hd_lt]
      unfold b2n; rfl
    have hdiff_b : ∀ j : Fin 3, bit (diff3 uV (buW m1 m2 k.1)) j.1 = (bit uV j.1 && !bit (buW m1 m2 k.1) j.1) := fun j => by
      unfold diff3; have hb := sa0_bit_mk3 (bit uV 0 && !bit (buW m1 m2 k.1) 0) (bit uV 1 && !bit (buW m1 m2 k.1) 1) (bit uV 2 && !bit (buW m1 m2 k.1) 2)
      fin_cases j; exact hb.2.1; exact hb.2.2.1; exact hb.2.2.2
    have hbb : (bit (buW m1 m2 k.1) 0 = true ↔ k.1 = 1 ∨ bit m1 k.1 = true) ∧
        (bit (buW m1 m2 k.1) 1 = true ↔ k.1 = 2 ∨ bit m2 k.1 = true) ∧
        (bit (buW m1 m2 k.1) 2 = true ↔ k.1 = 3 ∨ k.1 = 4) := by
      unfold buW; fin_cases k <;> cases bit m1 _ <;> cases bit m2 _ <;> decide
    have hdisj_be : Disjoint Cbase Cext := disjoint_left.mpr fun j h1 h2 => by
      have hm := (mem_filter.mp h1).2; have he := (mem_filter.mp h2).2
      rw [hdiff_b, Bool.and_eq_true] at he
      have hbt : bit (buW m1 m2 k.1) j.1 = true := by
        fin_cases j
        · exact hbb.1.mpr (Or.inr ((hm1_bit k).trans (decide_eq_true hm)))
        · exact hbb.2.1.mpr (Or.inr ((hm2_bit k).trans (decide_eq_true hm)))
        · change ws k ∈ T0.1 at hm; rw [hT0] at hm
          rcases (show ws k = x ∨ ws k = ws 3 ∨ ws k = ws 4 by simpa using hm) with h' | h' | h'
          · exact (hwkx h').elim
          · exact hbb.2.2.mpr (Or.inl (congrArg Fin.val (hws_inj h')))
          · exact hbb.2.2.mpr (Or.inr (congrArg Fin.val (hws_inj h')))
      rw [hbt] at he; simp at he
    let Cext_T := Cext.filter fun j => is ⟨j.1 + 1, by omega⟩ ∈ tc c (ws k)
    let Cext_P := Cext.filter fun j => is ⟨j.1 + 1, by omega⟩ ∉ tc c (ws k)
    have hCext_sp : Cext_T.card + Cext_P.card = Cext.card :=
      Finset.card_filter_add_card_filter_not (s := Cext) (fun j : Fin 3 => is ⟨j.1 + 1, by omega⟩ ∈ tc c (ws k))
    have hP_le : Cext_P.card ≤ maV - ba - pV := by
      let AXk := A.filter fun q => x ∈ q.1 ∧ ws k ∈ q.1
      let pzSk := A.filter fun q => q.2 ∈ F4 ∧ ws k ∈ q.1 ∧ (q.1 ∩ Y).Nonempty
      let APk := A.filter fun q => (∃ j ∈ Cext_P, q.2 = is ⟨j.1 + 1, by omega⟩) ∧ ws k ∈ q.1 ∧ x ∉ q.1
      have hAX_ge : ba ≤ AXk.card := by
        dsimp only [ba]; by_cases hk3 : k.1 < 3
        · rw [if_pos (Nat.blt_eq.mpr hk3)]; fin_cases k
          · exact Finset.one_le_card.mpr ⟨({x, ws 0}, is 0), mem_filter.mpr ⟨hA0, by simp, by simp⟩⟩
          · exact Finset.one_le_card.mpr ⟨({x, ws 1}, is 1), mem_filter.mpr ⟨hA1, by simp, by simp⟩⟩
          · exact Finset.one_le_card.mpr ⟨({x, ws 2}, is 2), mem_filter.mpr ⟨hA2, by simp, by simp⟩⟩
          · simp at hk3
          · simp at hk3
        · rw [if_neg (by rw [Nat.blt_eq]; exact hk3)]; exact Nat.zero_le _
      have hAP_ge : Cext_P.card ≤ APk.card := by
        have hex : ∀ j ∈ Cext_P, ∃ q ∈ APk, q.2 = is ⟨j.1 + 1, by omega⟩ := fun j hj => by
          have hj1 := (mem_filter.mp (mem_filter.mp hj).1).2
          have hnt := (mem_filter.mp hj).2
          rw [hdiff_b, Bool.and_eq_true] at hj1
          have hused : is ⟨j.1 + 1, by omega⟩ ∈ used c A (ws k) := of_decide_eq_true ((hu_bit j).symm.trans hj1.1)
          obtain ⟨q, hqA, hwkq, hqc⟩ := mem_pc.mp ((mem_union.mp hused).resolve_left hnt)
          have hxq : x ∉ q.1 := fun hxin => by
            obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
            have hxe : q.1 = {x, ws k} := by rw [hqe, (show x = ws k ∨ x = z by simpa [hqe] using hxin).resolve_left hwkx.symm, Finset.pair_comm]
            have hbt : bit (buW m1 m2 k.1) j.1 = true := by
              fin_cases j
              · have hk1 : k = 1 := by
                  by_contra hne
                  have hqne : q ≠ ({x, ws 1}, is 1) := fun he => hne (hws_inj (by
                    have hf : ({x, ws k} : B) = {x, ws 1} := hxe.symm.trans (congrArg Prod.fst he)
                    have hm : ws k ∈ ({x, ws 1} : B) := by rw [← hf]; simp
                    exact (show ws k = x ∨ ws k = ws 1 by simpa using hm).resolve_left hwkx))
                  exact disjoint_left.mp ((hA.2 q hqA _ hA1 hqne).2 hqc) hxin (by simp)
                exact hbb.1.mpr (Or.inl (by rw [hk1]; rfl))
              · have hk2 : k = 2 := by
                  by_contra hne
                  have hqne : q ≠ ({x, ws 2}, is 2) := fun he => hne (hws_inj (by
                    have hf : ({x, ws k} : B) = {x, ws 2} := hxe.symm.trans (congrArg Prod.fst he)
                    have hm : ws k ∈ ({x, ws 2} : B) := by rw [← hf]; simp
                    exact (show ws k = x ∨ ws k = ws 2 by simpa using hm).resolve_left hwkx))
                  exact disjoint_left.mp ((hA.2 q hqA _ hA2 hqne).2 hqc) hxin (by simp)
                exact hbb.2.1.mpr (Or.inl (by rw [hk2]; rfl))
              · exfalso; exact disjoint_left.mp ((hA.1 q hqA).2 T0 (hT0c.trans hqc.symm)) (by rw [hT0]; simp) hxin
            rw [hbt] at hj1; simp at hj1
          exact ⟨q, mem_filter.mpr ⟨hqA, ⟨j, hj, hqc⟩, hwkq, hxq⟩, hqc⟩
        exact card_le_card_of_injOn (fun j => if h : j ∈ Cext_P then (hex j h).choose else p0)
          (fun j hj => by dsimp only; have hj' : j ∈ Cext_P := hj; rw [dif_pos hj']; exact Finset.mem_coe.mpr (hex j hj').choose_spec.1)
          (fun j1 h1 j2 h2 heq => by
            dsimp only at heq; have h1' : j1 ∈ Cext_P := h1; have h2' : j2 ∈ Cext_P := h2
            rw [dif_pos h1', dif_pos h2'] at heq
            have hc' := ((hex j1 h1').choose_spec.2.symm.trans (congrArg Prod.snd heq)).trans (hex j2 h2').choose_spec.2
            exact Fin.ext (by have := congrArg Fin.val (his_inj hc'); simpa using this))
      have hd1 : Disjoint AXk pzSk := disjoint_left.mpr fun q h1 h2 => by
        obtain ⟨hqA, hxq, hwkq⟩ := mem_filter.mp h1; obtain ⟨_, _, _, ⟨y, hy⟩⟩ := mem_filter.mp h2
        obtain ⟨z, _, hqe⟩ := ends (pair2 (hA.1 q hqA).1) hwkq
        have hxe : q.1 = {ws k, x} := by rw [hqe, (show x = ws k ∨ x = z by simpa [hqe] using hxq).resolve_left hwkx.symm]
        rcases (show y = ws k ∨ y = x by simpa [hxe] using (mem_inter.mp hy).1) with rfl | rfl
        · exact hwk_notY (mem_inter.mp hy).2
        · exact hxY (mem_inter.mp hy).2
      have hd2 : Disjoint AXk APk := disjoint_left.mpr fun q h1 h2 => (mem_filter.mp h2).2.2.2 (mem_filter.mp h1).2.1
      have hd3 : Disjoint pzSk APk := disjoint_left.mpr fun q h1 h2 => by
        obtain ⟨j, _, hqc⟩ := (mem_filter.mp h2).2.1
        exact disjoint_left.mp hFU.1 (mem_filter.mp h1).2.1 (by rw [hqc]; fin_cases j <;> simp)
      have hsub : AXk ∪ pzSk ∪ APk ⊆ ai A (ws k) :=
        union_subset (union_subset (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩)
          (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩))
          (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2.1⟩)
      have hc' : AXk.card + pzSk.card + APk.card ≤ ac A (ws k) := by
        have h' := card_le_card hsub
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd2, hd3⟩), card_union_of_disjoint hd1] at h'; exact h'
      change pV = pzSk.card at hpV
      clear * - hc' hma hAX_ge hpV hAP_ge; omega
    have hsub_im : (Cbase ∪ Cext_T).image (fun j : Fin 3 => is ⟨j.1 + 1, by omega⟩) ⊆ TU3.image c := fun col hcol => by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hcol
      rcases mem_union.mp hj with hb | he
      · let B0 := match j.1 with | 0 => B1 | 1 => B2 | _ => T0
        have hB0c : c B0 = is ⟨j.1 + 1, by omega⟩ := by fin_cases j; exact hB1c; exact hB2c; exact hT0c
        refine mem_image.mpr ⟨B0, mem_filter.mpr ⟨mem_attach _ _, ?_, (mem_filter.mp hb).2⟩, hB0c⟩
        rw [hB0c]; fin_cases j <;> simp [U3]
      · obtain ⟨T, hwkT, hTc⟩ := mem_tc.mp (mem_filter.mp he).2
        refine mem_image.mpr ⟨T, mem_filter.mpr ⟨mem_attach _ _, ?_, hwkT⟩, hTc⟩
        rw [hTc]; fin_cases j <;> simp [U3]
    have hinj_is : Set.InjOn (fun j : Fin 3 => is ⟨j.1 + 1, by omega⟩) (Cbase ∪ Cext_T : Finset (Fin 3)) :=
      fun j1 _ j2 _ h => Fin.ext (by have := congrArg Fin.val (his_inj h); simpa using this)
    have hle := card_le_card hsub_im
    rw [card_image_of_injOn hinj_is, card_union_of_disjoint (disjoint_of_subset_right (filter_subset _ _) hdisj_be),
        ← hcard_im, hCbase_card] at hle
    change td0W m1 m2 k.1 + Cext_T.card ≤ TU3.card at hle
    dsimp only [maxAU]; rw [minN_eq]
    clear * - hle hCext_sp hCext_card hP_le; omega
  have htdF_le : TF4.card ≤ tdFv := by dsimp only [tdFv]; clear * - htd_le_mx htd_split hTU3_ge; omega
  split_ifs with hk0
  · rw [minN_eq]; refine le_min ?_ htdF_le
    obtain ⟨f0, hf0_notx, hf0_notw0⟩ := hf0x
    have hk0' : k = 0 := Fin.ext hk0; subst hk0'
    have hinj : Set.InjOn c (TF4 : Set ↑(Triples M)) := fun T1 h1 T2 h2 heq => by
      by_contra hne
      exact hc T1 T2 hne ⟨ws 0, mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩⟩ heq
    rw [← card_image_of_injOn hinj]
    have hF4c : F4.card = 4 := by
      have hu := card_union_of_disjoint hFU.1
      have hU3c : U3.card = 3 := by
        dsimp only [U3]; rw [card_insert_of_notMem (by simp [his_inj.ne (by decide : (1 : Fin 4) ≠ 2), his_inj.ne (by decide : (1 : Fin 4) ≠ 3)]),
          card_pair (his_inj.ne (by decide : (2 : Fin 4) ≠ 3))]
      change (a1a0_F4 M c A x p0 ∪ {is 1, is 2, is 3}).card = F4.card + U3.card at hu
      rw [hFU.2.1, card_univ, Fintype.card_fin, hU3c] at hu; clear * - hu; omega
    have hi0_F4 : is 0 ∈ F4 := by dsimp only [F4, a1a0_F4]; rw [hp0_eq]; simp
    have hf0_F4 : f0 ∈ F4 := by dsimp only [F4, a1a0_F4]; exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _, hf0_notx⟩)
    have hne_i0_f0 : is 0 ≠ f0 := fun h => hf0_notx (h ▸ by rw [hux]; simp)
    have hsub2 : TF4.image c ⊆ (F4.erase (is 0)).erase f0 := fun col hcol => by
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hcol
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, (mem_filter.mp hT).2.1⟩⟩
      · intro hcf; exact hf0_notw0 (mem_union_left _ (mem_tc.mpr ⟨T, (mem_filter.mp hT).2.2, hcf⟩))
      · intro hci; exact disjoint_left.mp ((hA.1 _ hA0).2 T hci) (mem_filter.mp hT).2.2 (by simp)
    have hc2 : ((F4.erase (is 0)).erase f0).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne_i0_f0.symm, hf0_F4⟩), card_erase_of_mem hi0_F4, hF4c]
    exact (card_le_card hsub2).trans_eq hc2
  · exact htdF_le
end E19H4Absorb7Pd9H3_H2_H1
namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
open Finset E19H4Absorb7Pd9 SubA0E0Decide
open private QuadFrame QuadCore from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V S I Entry Assign Triples Paint Proper pd td Valid rdeg ac phi csz balScore used from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private E19H4Absorb7Pd9H3_H2.a1a0_Y5 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
def H1 : Prop :=
  DpA0E0Ok → G1 → G2 → G3 → G4 →
  ∀ (L M : S), QuadFrame L → QuadCore L M → (Triples M).card ≤ 10 →
    (∃ x : V, pd M x = 9) → (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c → (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6) →
    (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 0 → False) →
    ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 → ac A x = 3 → td M x = 1 →
      ∀ p : Entry, p ∈ A → x ∈ p.1 →
        (∃ f : I, f ∉ used c A x ∧ ∃ w ∈ p.1, w ≠ x ∧ f ∉ used c A w) →
        (∀ q ∈ A, x ∈ q.1 → q ≠ p → ∀ w ∈ q.1, w ≠ x → ∀ f : I, f ∉ used c A x → f ∈ used c A w) →
        (E19H4Absorb7Pd9H3_H2.a1a0_Y5 M c A x p).card = 0 → False
def H2 : Prop :=
  DpA0E0Ok → G1 → G2 → G3 → G4 →
  ∀ (L M : S), QuadFrame L → QuadCore L M → 11 ≤ (Triples M).card →
    (∃ x : V, pd M x = 9) → (¬ ∃ c6 : Paint M 6, Proper c6) →
    ∀ (c : Paint M 7), Proper c → (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') →
    (∀ i : I, 1 ≤ csz c i) →
    (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6) →
    (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 0 → False) →
    ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) →
    ∀ x : V, rdeg M A x = 6 → ac A x = 3 → td M x = 1 →
      ∀ p : Entry, p ∈ A → x ∈ p.1 →
        (∃ f : I, f ∉ used c A x ∧ ∃ w ∈ p.1, w ≠ x ∧ f ∉ used c A w) →
        (∀ q ∈ A, x ∈ q.1 → q ≠ p → ∀ w ∈ q.1, w ≠ x → ∀ f : I, f ∉ used c A x → f ∈ used c A w) →
        (E19H4Absorb7Pd9H3_H2.a1a0_Y5 M c A x p).card = 0 → False
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 hDp L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 A hA hmin x hrx hac htd p hp hxp hrec hnonrec hY5
  by_contra hno
  have key : ∀ m1 m2 : Nat, (m1 < 32 ∧ m2 < 32 ∧ bit m1 1 = false ∧ bit m2 2 = false ∧
            pop5 (and5 m1 24) ≤ 1 ∧ pop5 (and5 m2 24) ≤ 1 ∧ pop5 m1 ≤ 4 ∧ pop5 m2 ≤ 4 ∧
            pop5 (and5 m1 m2) ≤ 1 ∧ pop5 m1 ≤ pop5 m2 ∧ bit m1 4 = false) →
      checkPairV7 m1 m2 = false := fun m1 m2 hs => by
    cases h : checkPairV7 m1 m2
    · rfl
    · exact absurd ⟨m1, m2, hs, h⟩ hno
  have hG1 : G1 :=
    ⟨key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide)⟩
  have hG2 : G2 :=
    ⟨key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide)⟩
  have hG3 : G3 :=
    ⟨key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide)⟩
  have hG4 : G4 :=
    ⟨key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide), key _ _ (by decide)⟩
  by_cases h10 : (Triples M).card ≤ 10
  · exact h1 hDp hG1 hG2 hG3 hG4 L M hL hM h10 h9 hno6 c hc hbal hpos hr6 hnoA0 A hA hmin x hrx hac htd p hp hxp hrec hnonrec hY5
  · exact h2 hDp hG1 hG2 hG3 hG4 L M hL hM (by omega) h9 hno6 c hc hbal hpos hr6 hnoA0 A hA hmin x hrx hac htd p hp hxp hrec hnonrec hY5
end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
