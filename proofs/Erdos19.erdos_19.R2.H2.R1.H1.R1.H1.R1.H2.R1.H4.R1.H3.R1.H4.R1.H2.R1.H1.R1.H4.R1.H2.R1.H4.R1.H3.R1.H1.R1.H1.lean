import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1

/-! Proof of P4.H4.R1.H2: no chordless 3-cycle in S_5 at k = 7, pd <= 9. -/

open private Point Block Space pairs large pairDegree largeDegree quadDegree QuadFrame QuadCore
  QuadFrame.vertexBudget QuadFrame.maxSize QuadFrame.hasQuad QuadFrame.enoughLarge QuadFrame.linear
  QuadCore.subset QuadCore.vertexBudget
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
  Valid ti ai ac tc pc used remaining rdeg phi cblk csz balScore nb S5 e5 phi2 IsChordlessCycle cover
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace E19H4NoC3
open Finset E19QuadTight E19H4Absorb7Pd9
open scoped Classical

-- ============================================================
-- Section 1: Global QuadFrame / QuadCore Budgets
-- ============================================================

lemma pd_eq_pairDegree (M : S) (v : V) : pd M v = pairDegree M v := by
  unfold pd PairDegree Pairs pairDegree
  congr 1; ext e; simp [mem_filter, and_assoc]

lemma td_le_largeDegree {L M : S} (hM : QuadCore L M) (v : V) :
    td M v ≤ largeDegree L v := by
  unfold td Triples largeDegree
  refine card_le_card fun b hb => ?_
  obtain ⟨hb1, hv⟩ := mem_filter.mp hb
  obtain ⟨hbM, hb3⟩ := mem_filter.mp hb1
  exact mem_filter.mpr ⟨QuadCore.subset hM hbM, hb3, hv⟩

lemma largeDegree_le_five {L : S} (hL : QuadFrame L) (v : V) : largeDegree L v ≤ 5 := by
  have hb := QuadFrame.vertexBudget hL v
  omega

lemma sum_largeDegree_eq {L : S} (hL : QuadFrame L) :
    ∑ v : V, largeDegree L v = 3 * (large L).card + (L.filter fun b => b.card = 4).card := by
  have h1 : ∑ v : V, largeDegree L v = ∑ b ∈ large L, b.card := by
    unfold largeDegree large
    calc ∑ v : V, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card
        = ∑ v : V, ∑ b ∈ L.filter (fun b => 3 ≤ b.card), if v ∈ b then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, filter_filter, card_eq_sum_ones]
      _ = ∑ b ∈ L.filter (fun b => 3 ≤ b.card), ∑ v : V, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L.filter (fun b => 3 ≤ b.card), b.card := by
          refine sum_congr rfl fun b _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  rw [h1]
  have hq : L.filter (fun b => b.card = 4) = (large L).filter (fun b => b.card = 4) := by
    ext b; simp only [large, mem_filter]; constructor
    · rintro ⟨hb, h4⟩; exact ⟨⟨hb, by omega⟩, h4⟩
    · rintro ⟨⟨hb, _⟩, h4⟩; exact ⟨hb, h4⟩
  rw [hq]
  calc ∑ b ∈ large L, b.card
      = ∑ b ∈ large L, (3 + if b.card = 4 then 1 else 0) := by
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨hbL, hb3⟩ := mem_filter.mp hb
        have hb4 := QuadFrame.maxSize hL b hbL
        interval_cases b.card <;> decide
    _ = 3 * (large L).card + ((large L).filter fun b => b.card = 4).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]

lemma sum_quadDegree_eq {L : S} :
    ∑ v : V, quadDegree L v = 4 * (L.filter fun b => b.card = 4).card := by
  have h1 : ∑ v : V, quadDegree L v = ∑ b ∈ L.filter (fun b => b.card = 4), b.card := by
    unfold quadDegree
    calc ∑ v : V, (L.filter fun b => b.card = 4 ∧ v ∈ b).card
        = ∑ v : V, ∑ b ∈ L.filter (fun b => b.card = 4), if v ∈ b then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_filter, filter_filter, card_eq_sum_ones]
      _ = ∑ b ∈ L.filter (fun b => b.card = 4), ∑ v : V, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L.filter (fun b => b.card = 4), b.card := by
          refine sum_congr rfl fun b _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
  rw [h1]
  calc ∑ b ∈ L.filter (fun b => b.card = 4), b.card
      = ∑ _b ∈ L.filter (fun b => b.card = 4), 4 :=
        sum_congr rfl fun b hb => (mem_filter.mp hb).2
    _ = 4 * (L.filter fun b => b.card = 4).card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma sum_pd_add_6m_6q_le_132 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (∑ v : V, pd M v) + 6 * (large L).card + 6 * (L.filter fun b => b.card = 4).card ≤ 132 := by
  have hsum : ∑ v : V, (pd M v + 2 * largeDegree L v + quadDegree L v) ≤ ∑ _v : V, 11 := by
    refine sum_le_sum fun v _ => ?_
    rw [pd_eq_pairDegree]
    exact QuadCore.vertexBudget hM v
  have h132 : ∑ _v : V, (11 : ℕ) = 132 := by decide
  rw [h132, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_largeDegree_eq hL, sum_quadDegree_eq] at hsum
  omega

lemma sum_rdeg_add_used_le_132 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) :
    (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) +
      3 * (large L).card + 5 * (L.filter fun b => b.card = 4).card ≤ 132 := by
  have hpd := sum_pd_add_6m_6q_le_132 hL hM
  have hsplit : ∑ v : V, pd M v = (∑ v : V, rdeg M A v) + (∑ v : V, ac A v) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => (residual_split hA v).symm
  have hused : ∑ v : V, (used c A v).card = (∑ v : V, td M v) + (∑ v : V, ac A v) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => used_card hc hA v
  have htd : ∑ v : V, td M v ≤ ∑ v : V, largeDegree L v :=
    sum_le_sum fun v _ => td_le_largeDegree hM v
  rw [sum_largeDegree_eq hL] at htd
  omega

lemma sum_rdeg_eq_two_mul {M : S} {A : Assign} :
    ∑ v : V, rdeg M A v = 2 * (remaining M A).card := by
  calc ∑ v : V, rdeg M A v
      = ∑ v : V, ∑ e ∈ remaining M A, if v ∈ e then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        unfold rdeg PairDegree
        rw [← sum_filter, card_eq_sum_ones]
    _ = ∑ e ∈ remaining M A, ∑ v : V, if v ∈ e then 1 else 0 := sum_comm
    _ = ∑ e ∈ remaining M A, e.card := by
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
    _ = ∑ _e ∈ remaining M A, 2 :=
        sum_congr rfl fun e he => pair2 (mem_sdiff.mp he).1
    _ = 2 * (remaining M A).card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma sum_ac_eq_two_mul {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) :
    ∑ v : V, ac A v = 2 * A.card := by
  calc ∑ v : V, ac A v
      = ∑ v : V, ∑ p ∈ A, if v ∈ p.1 then 1 else 0 := by
        refine sum_congr rfl fun v _ => ?_
        unfold ac ai
        rw [← sum_filter, card_eq_sum_ones]
    _ = ∑ p ∈ A, ∑ v : V, if v ∈ p.1 then 1 else 0 := sum_comm
    _ = ∑ p ∈ A, p.1.card := by
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_eq_sum_ones]
    _ = ∑ _p ∈ A, 2 := sum_congr rfl fun p hp => pair2 (hA.1 p hp).1
    _ = 2 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma one_le_quad_card {L : S} (hL : QuadFrame L) :
    1 ≤ (L.filter fun b => b.card = 4).card := by
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  exact card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4⟩⟩

lemma sum_rdeg_add_used_le_100 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A) :
    (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) ≤ 100 := by
  have h1 := sum_rdeg_add_used_le_132 hL hM hc hA
  have hm := QuadFrame.enoughLarge hL
  have hq := one_le_quad_card hL
  omega

lemma card_D9_le_five {L M : S} (hL : QuadFrame L) (hM : QuadCore L M) :
    (univ.filter fun v : V => pd M v = 9).card ≤ 5 := by
  let D9 : B := univ.filter fun v : V => pd M v = 9
  change D9.card ≤ 5
  by_contra! hgt
  obtain ⟨Q, hQL, hQ4⟩ := QuadFrame.hasQuad hL
  have hQ_disj : Disjoint D9 Q := by
    refine disjoint_left.mpr fun v hvD hvQ => ?_
    have hpd9 : pd M v = 9 := (mem_filter.mp hvD).2
    rw [pd_eq_pairDegree] at hpd9
    have hqd1 : 1 ≤ quadDegree L v := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4, hvQ⟩⟩
    have hld1 : 1 ≤ largeDegree L v := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, by omega, hvQ⟩⟩
    have hvb := QuadCore.vertexBudget hM v
    omega
  have hD9_sub : D9 ⊆ (univ : B) \ Q := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ v, disjoint_left.mp hQ_disj hv⟩
  have hVQ_card : ((univ : B) \ Q).card = 8 := by
    rw [card_sdiff_of_subset (subset_univ Q), hQ4]; decide
  have hD9_le8 : D9.card ≤ 8 := (card_le_card hD9_sub).trans_eq hVQ_card
  have hld_D9 : ∀ v ∈ D9, largeDegree L v ≤ 1 := by
    intro v hv
    have hpd9 : pd M v = 9 := (mem_filter.mp hv).2
    rw [pd_eq_pairDegree] at hpd9
    have hvb := QuadCore.vertexBudget hM v
    omega
  have hQ_in_large : Q ∈ large L := mem_filter.mpr ⟨hQL, by omega⟩
  let L0 := (large L).erase Q
  have hL0_card : 8 ≤ L0.card := by
    have h := card_erase_of_mem hQ_in_large
    change L0.card = (large L).card - 1 at h
    have hm := QuadFrame.enoughLarge hL
    omega
  have hbmQ : ∀ b ∈ L0, 2 ≤ (b \ Q).card := by
    intro b hb
    obtain ⟨hbne, hbL⟩ := mem_erase.mp hb
    obtain ⟨hbM, hb3⟩ := mem_filter.mp hbL
    have hinter : (b ∩ Q).card ≤ 1 := QuadFrame.linear hL b hbM Q hQL hbne
    have hsd := card_sdiff_add_card_inter b Q
    omega
  let R := ((univ : B) \ Q) \ D9
  have hR_card : R.card = 8 - D9.card := by
    rw [card_sdiff_of_subset hD9_sub, hVQ_card]
  by_cases hD6 : D9.card = 6
  · let Lhit := L0.filter fun b => (b ∩ D9).Nonempty
    let Lin := L0.filter fun b => ¬ (b ∩ D9).Nonempty
    have hL0_part : L0.card = Lhit.card + Lin.card :=
      (card_filter_add_card_filter_not (s := L0) (p := fun b => (b ∩ D9).Nonempty)).symm
    have hhit_le : Lhit.card ≤ 6 := by
      calc Lhit.card
          ≤ ∑ b ∈ Lhit, (b ∩ D9).card := by
            rw [card_eq_sum_ones]
            exact sum_le_sum fun b hb => card_pos.mpr (mem_filter.mp hb).2
        _ = ∑ v ∈ D9, (Lhit.filter fun b => v ∈ b).card := by
            calc ∑ b ∈ Lhit, (b ∩ D9).card
                = ∑ b ∈ Lhit, ∑ v ∈ D9, if v ∈ b then 1 else 0 := by
                  refine sum_congr rfl fun b _ => ?_
                  rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [and_comm]
              _ = ∑ v ∈ D9, ∑ b ∈ Lhit, if v ∈ b then 1 else 0 := sum_comm
              _ = ∑ v ∈ D9, (Lhit.filter fun b => v ∈ b).card := by
                  refine sum_congr rfl fun v _ => ?_
                  rw [← sum_filter, card_eq_sum_ones]
        _ ≤ ∑ v ∈ D9, largeDegree L v := by
            refine sum_le_sum fun v _ => card_le_card fun b hb => ?_
            obtain ⟨hb1, hvb⟩ := mem_filter.mp hb
            obtain ⟨hbL, hb3⟩ := mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb1).1)
            exact mem_filter.mpr ⟨hbL, hb3, hvb⟩
        _ ≤ ∑ _v ∈ D9, 1 := sum_le_sum hld_D9
        _ = 6 := by rw [sum_const, smul_eq_mul, mul_one, hD6]
    have hR2 : R.card = 2 := by omega
    have hin_le : Lin.card ≤ 1 := by
      by_contra! h2
      obtain ⟨b1, hb1, b2, hb2, hne⟩ := one_lt_card.mp h2
      have hsub1 : R ⊆ b1 := by
        have h1 : b1 \ Q ⊆ R := by
          intro v hv
          obtain ⟨hvb, hvQ⟩ := mem_sdiff.mp hv
          refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvQ⟩, fun hvD => ?_⟩
          exact (mem_filter.mp hb1).2 ⟨v, mem_inter.mpr ⟨hvb, hvD⟩⟩
        have heq := eq_of_subset_of_card_le h1 (by have := hbmQ b1 (mem_filter.mp hb1).1; omega)
        exact heq ▸ sdiff_subset
      have hsub2 : R ⊆ b2 := by
        have h1 : b2 \ Q ⊆ R := by
          intro v hv
          obtain ⟨hvb, hvQ⟩ := mem_sdiff.mp hv
          refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvQ⟩, fun hvD => ?_⟩
          exact (mem_filter.mp hb2).2 ⟨v, mem_inter.mpr ⟨hvb, hvD⟩⟩
        have heq := eq_of_subset_of_card_le h1 (by have := hbmQ b2 (mem_filter.mp hb2).1; omega)
        exact heq ▸ sdiff_subset
      have hRsub : R ⊆ b1 ∩ b2 := subset_inter hsub1 hsub2
      have hb1L := (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb1).1)).1
      have hb2L := (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb2).1)).1
      have hlin := QuadFrame.linear hL b1 hb1L b2 hb2L hne
      have hle := card_le_card hRsub
      omega
    omega
  · have hD7 : 7 ≤ D9.card := by omega
    have hlow : 2 * L0.card ≤ ∑ b ∈ L0, (b \ Q).card := by
      calc 2 * L0.card = ∑ _b ∈ L0, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ L0, (b \ Q).card := sum_le_sum hbmQ
    have hswap : ∑ b ∈ L0, (b \ Q).card ≤ ∑ v ∈ (univ : B) \ Q, largeDegree L v := by
      calc ∑ b ∈ L0, (b \ Q).card
          = ∑ b ∈ L0, ∑ v ∈ (univ : B) \ Q, if v ∈ b then 1 else 0 := by
            refine sum_congr rfl fun b _ => ?_
            rw [← sum_filter, card_eq_sum_ones]; congr 1; ext v; simp [and_comm]
        _ = ∑ v ∈ (univ : B) \ Q, ∑ b ∈ L0, if v ∈ b then 1 else 0 := sum_comm
        _ = ∑ v ∈ (univ : B) \ Q, (L0.filter fun b => v ∈ b).card := by
            refine sum_congr rfl fun v _ => ?_
            rw [← sum_filter, card_eq_sum_ones]
        _ ≤ ∑ v ∈ (univ : B) \ Q, largeDegree L v := by
            refine sum_le_sum fun v _ => card_le_card fun b hb => ?_
            obtain ⟨hb1, hvb⟩ := mem_filter.mp hb
            obtain ⟨hbL, hb3⟩ := mem_filter.mp (mem_of_mem_erase hb1)
            exact mem_filter.mpr ⟨hbL, hb3, hvb⟩
    have hsplit : ∑ v ∈ (univ : B) \ Q, largeDegree L v =
        (∑ v ∈ D9, largeDegree L v) + (∑ v ∈ R, largeDegree L v) := by
      have hun : D9 ∪ R = (univ : B) \ Q := union_sdiff_of_subset hD9_sub
      rw [← hun, sum_union disjoint_sdiff]
    have hs1 : ∑ v ∈ D9, largeDegree L v ≤ D9.card := by
      calc _ ≤ ∑ _v ∈ D9, 1 := sum_le_sum hld_D9
        _ = D9.card := by rw [sum_const, smul_eq_mul, mul_one]
    have hs2 : ∑ v ∈ R, largeDegree L v ≤ 5 * R.card := by
      calc _ ≤ ∑ _v ∈ R, 5 := sum_le_sum fun v _ => largeDegree_le_five hL v
        _ = 5 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega

-- ============================================================
-- Section 2: m_L = 9, q_L = 1 with 3 ld=1 triples is 6-colorable
-- ============================================================

-- Pigeonhole: if X is a family of blocks in L all containing x and avoiding y,
-- and b in L contains y and avoids x with b.card - 1 < X.card, then b misses some block of X.
private lemma exists_disjoint_of_card_gt {L : S} (hL : QuadFrame L)
    {X : S} (hXL : X ⊆ L) {x y : V}
    (hxX : ∀ a ∈ X, x ∈ a) (hyX : ∀ a ∈ X, y ∉ a)
    {b : B} (_hbL : b ∈ L) (hyb : y ∈ b) (hxb : x ∉ b)
    (hlt : b.card - 1 < X.card) : ∃ a ∈ X, ¬ (a ∩ b).Nonempty := by
  by_contra! hall
  have hpick : ∀ a ∈ X, ∃ z ∈ b.erase y, z ∈ a := by
    intro a ha
    obtain ⟨z, hz⟩ := hall a ha
    obtain ⟨hza, hzb⟩ := mem_inter.mp hz
    exact ⟨z, mem_erase.mpr ⟨fun h => hyX a ha (h ▸ hza), hzb⟩, hza⟩
  choose f hf1 hf2 using hpick
  have hinj : Set.InjOn (fun a => if ha : a ∈ X then f a ha else y) X := by
    intro a1 ha1 a2 ha2 heq
    have ha1' : a1 ∈ X := ha1
    have ha2' : a2 ∈ X := ha2
    dsimp only at heq
    have hfa : f a1 ha1' = f a2 ha2' := by rwa [dif_pos ha1', dif_pos ha2'] at heq
    by_contra hne
    have hza1 : f a1 ha1 ∈ a1 := hf2 a1 ha1
    have hza2 : f a1 ha1 ∈ a2 := hfa ▸ hf2 a2 ha2
    have hzb : f a1 ha1 ∈ b := mem_of_mem_erase (hf1 a1 ha1)
    have hzx : f a1 ha1 ≠ x := fun h => hxb (h ▸ hzb)
    have hsub : ({x, f a1 ha1} : B) ⊆ a1 ∩ a2 := by
      intro z hz; rcases (show z = x ∨ z = f a1 ha1 by simpa using hz) with rfl | rfl
      · exact mem_inter.mpr ⟨hxX a1 ha1, hxX a2 ha2⟩
      · exact mem_inter.mpr ⟨hza1, hza2⟩
    have h2 := card_le_card hsub
    rw [card_pair hzx.symm] at h2
    have hlin := QuadFrame.linear hL a1 (hXL ha1) a2 (hXL ha2) hne
    omega
  have him : (X.image fun a => if ha : a ∈ X then f a ha else y) ⊆ b.erase y := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    simp only [ha, ↓reduceDIte]
    exact hf1 a ha
  have hle : X.card ≤ (b.erase y).card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card him
  rw [card_erase_of_mem hyb] at hle
  omega

private lemma no_K7_with_d1 {L : S} (hL : QuadFrame L)
    (hq1 : (L.filter fun b => b.card = 4).card = 1)
    {K : S} (hKsub : K ⊆ large L) (hK7 : K.card = 7)
    (hKclq : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty)
    {T : B} (hTK : T ∈ K) (hT3 : T.card = 3)
    {u : V} (huT : u ∈ T) (hu1 : largeDegree L u = 1) : False := by
  have hTL : T ∈ L := (mem_filter.mp (hKsub hTK)).1
  have hu_only : ∀ b ∈ K.erase T, u ∉ b := by
    intro b hb hub
    obtain ⟨hbne, hbK⟩ := mem_erase.mp hb
    obtain ⟨hbL, hb3⟩ := mem_filter.mp (hKsub hbK)
    have h2 : ({T, b} : S).card ≤ largeDegree L u := by
      refine card_le_card fun x hx => ?_
      rcases (show x = T ∨ x = b by simpa using hx) with rfl | rfl
      · exact mem_filter.mpr ⟨hTL, by omega, huT⟩
      · exact mem_filter.mpr ⟨hbL, hb3, hub⟩
    rw [card_pair hbne.symm] at h2; omega
  have hTe_card : (T.erase u).card = 2 := by rw [card_erase_of_mem huT, hT3]
  obtain ⟨x1, x2, hx12, hTeq⟩ := card_eq_two.mp hTe_card
  have hx1T : x1 ∈ T := mem_of_mem_erase (by rw [hTeq]; simp)
  have hx2T : x2 ∈ T := mem_of_mem_erase (by rw [hTeq]; simp)
  let K0 := K.erase T
  have hK06 : K0.card = 6 := by rw [card_erase_of_mem hTK, hK7]
  let A1 := K0.filter fun b => x1 ∈ b
  let A2 := K0.filter fun b => x2 ∈ b
  have hA1L : A1 ⊆ L := fun b hb => (mem_filter.mp (hKsub (mem_of_mem_erase (mem_filter.mp hb).1))).1
  have hA2L : A2 ⊆ L := fun b hb => (mem_filter.mp (hKsub (mem_of_mem_erase (mem_filter.mp hb).1))).1
  have hdisjA : Disjoint A1 A2 := by
    refine disjoint_left.mpr fun b hb1 hb2 => ?_
    obtain ⟨hbK0, hx1b⟩ := mem_filter.mp hb1
    have hx2b := (mem_filter.mp hb2).2
    obtain ⟨hbne, hbK⟩ := mem_erase.mp hbK0
    have hlin := QuadFrame.linear hL T hTL b (mem_filter.mp (hKsub hbK)).1 hbne.symm
    have hsub : ({x1, x2} : B) ⊆ T ∩ b := by
      intro z hz; rcases (show z = x1 ∨ z = x2 by simpa using hz) with rfl | rfl
      · exact mem_inter.mpr ⟨hx1T, hx1b⟩
      · exact mem_inter.mpr ⟨hx2T, hx2b⟩
    have h2 := card_le_card hsub; rw [card_pair hx12] at h2; omega
  have hunionA : A1 ∪ A2 = K0 := by
    ext b; simp only [A1, A2, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hb
      obtain ⟨hbne, hbK⟩ := mem_erase.mp hb
      obtain ⟨z, hz⟩ := hKclq T hTK b hbK hbne.symm
      obtain ⟨hzT, hzb⟩ := mem_inter.mp hz
      have hzu : z ≠ u := fun h => hu_only b hb (h ▸ hzb)
      have hz' : z ∈ T.erase u := mem_erase.mpr ⟨hzu, hzT⟩
      rw [hTeq] at hz'
      rcases (show z = x1 ∨ z = x2 by simpa using hz') with rfl | rfl
      · exact Or.inl ⟨hb, hzb⟩
      · exact Or.inr ⟨hb, hzb⟩
  have hsumA : A1.card + A2.card = 6 := by
    rw [← card_union_of_disjoint hdisjA, hunionA, hK06]
  have hA1_le4 : A1.card ≤ 4 := by
    have h1 : A1.card + 1 ≤ largeDegree L x1 := by
      have hsub : insert T A1 ⊆ L.filter (fun b => 3 ≤ b.card ∧ x1 ∈ b) := by
        intro b hb; rcases mem_insert.mp hb with rfl | hb1
        · exact mem_filter.mpr ⟨hTL, by omega, hx1T⟩
        · obtain ⟨hbK0, hx1b⟩ := mem_filter.mp hb1
          obtain ⟨hbL, hb3⟩ := mem_filter.mp (hKsub (mem_of_mem_erase hbK0))
          exact mem_filter.mpr ⟨hbL, hb3, hx1b⟩
      have hTn : T ∉ A1 := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hTn] at hc; exact hc
    have := largeDegree_le_five hL x1; omega
  have hA2_le4 : A2.card ≤ 4 := by
    have h1 : A2.card + 1 ≤ largeDegree L x2 := by
      have hsub : insert T A2 ⊆ L.filter (fun b => 3 ≤ b.card ∧ x2 ∈ b) := by
        intro b hb; rcases mem_insert.mp hb with rfl | hb2
        · exact mem_filter.mpr ⟨hTL, by omega, hx2T⟩
        · obtain ⟨hbK0, hx2b⟩ := mem_filter.mp hb2
          obtain ⟨hbL, hb3⟩ := mem_filter.mp (hKsub (mem_of_mem_erase hbK0))
          exact mem_filter.mpr ⟨hbL, hb3, hx2b⟩
      have hTn : T ∉ A2 := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hTn] at hc; exact hc
    have := largeDegree_le_five hL x2; omega
  have hA1_no2 : ∀ a ∈ A1, x2 ∉ a := fun a ha h =>
    disjoint_left.mp hdisjA ha (mem_filter.mpr ⟨(mem_filter.mp ha).1, h⟩)
  have hA2_no1 : ∀ a ∈ A2, x1 ∉ a := fun a ha h =>
    disjoint_left.mp hdisjA (mem_filter.mpr ⟨(mem_filter.mp ha).1, h⟩) ha
  by_cases h41 : A1.card = 4
  · have hA2ne : A2.Nonempty := card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hA2ne
    have hbL := hA2L hb
    have hb4 := QuadFrame.maxSize hL b hbL
    obtain ⟨a, ha, hno⟩ := exists_disjoint_of_card_gt hL hA1L
      (fun a ha => (mem_filter.mp ha).2) hA1_no2 hbL (mem_filter.mp hb).2 (hA2_no1 b hb) (by omega)
    exact hno (hKclq a (mem_of_mem_erase (mem_filter.mp ha).1) b (mem_of_mem_erase (mem_filter.mp hb).1)
      (fun he => disjoint_left.mp hdisjA ha (he ▸ hb)))
  · by_cases h42 : A2.card = 4
    · have hA1ne : A1.Nonempty := card_pos.mp (by omega)
      obtain ⟨b, hb⟩ := hA1ne
      have hbL := hA1L hb
      have hb4 := QuadFrame.maxSize hL b hbL
      obtain ⟨a, ha, hno⟩ := exists_disjoint_of_card_gt hL hA2L
        (fun a ha => (mem_filter.mp ha).2) hA2_no1 hbL (mem_filter.mp hb).2 (hA1_no2 b hb) (by omega)
      exact hno (hKclq a (mem_of_mem_erase (mem_filter.mp ha).1) b (mem_of_mem_erase (mem_filter.mp hb).1)
        (fun he => disjoint_left.mp hdisjA (he ▸ hb) ha))
    · have h31 : A1.card = 3 := by omega
      have h32 : A2.card = 3 := by omega
      -- At most 1 quad in K0, so at least one of A1, A2 has a triple!
      have hex_tri : (∃ b ∈ A2, b.card = 3) ∨ (∃ b ∈ A1, b.card = 3) := by
        by_contra! hno
        have hqA2 : A2 ⊆ L.filter fun b => b.card = 4 := by
          intro b hb
          have hbL := hA2L hb
          have hb3 := (mem_filter.mp (hKsub (mem_of_mem_erase (mem_filter.mp hb).1))).2
          have hb4 := QuadFrame.maxSize hL b hbL
          have hne3 := hno.1 b hb
          exact mem_filter.mpr ⟨hbL, by omega⟩
        have hle := card_le_card hqA2; omega
      rcases hex_tri with ⟨b, hb, hb3⟩ | ⟨b, hb, hb3⟩
      · obtain ⟨a, ha, hno⟩ := exists_disjoint_of_card_gt hL hA1L
          (fun a ha => (mem_filter.mp ha).2) hA1_no2 (hA2L hb) (mem_filter.mp hb).2 (hA2_no1 b hb) (by omega)
        exact hno (hKclq a (mem_of_mem_erase (mem_filter.mp ha).1) b (mem_of_mem_erase (mem_filter.mp hb).1)
          (fun he => disjoint_left.mp hdisjA ha (he ▸ hb)))
      · obtain ⟨a, ha, hno⟩ := exists_disjoint_of_card_gt hL hA2L
          (fun a ha => (mem_filter.mp ha).2) hA2_no1 (hA1L hb) (mem_filter.mp hb).2 (hA1_no2 b hb) (by omega)
        exact hno (hKclq a (mem_of_mem_erase (mem_filter.mp ha).1) b (mem_of_mem_erase (mem_filter.mp hb).1)
          (fun he => disjoint_left.mp hdisjA (he ▸ hb) ha))

-- Helper: color a Finset U of size k with Fin k injectively
private lemma exists_inj_fin {α : Type*} (U : Finset α) (hpos : 0 < U.card) :
    ∃ f : α → Fin U.card, Set.InjOn f U := by
  have heq : Fintype.card U = U.card := Fintype.card_coe U
  let e : U ≃ Fin U.card := Fintype.equivFinOfCardEq heq
  refine ⟨fun x => if hx : x ∈ U then e ⟨x, hx⟩ else ⟨0, hpos⟩, ?_⟩
  intro x hx y hy hxy
  have hx' : x ∈ U := hx
  have hy' : y ∈ U := hy
  dsimp only at hxy
  rw [dif_pos hx', dif_pos hy'] at hxy
  exact congrArg Subtype.val (e.injective hxy)

-- Graph-theoretic 6-coloring of 8 vertices with no K_7
private lemma col6_of_eight_no_K7 {α : Type*} (U : Finset α) (hU8 : U.card = 8)
    (adj : α → α → Prop) (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (hno7 : ∀ K ⊆ U, K.card = 7 → ¬ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → adj a b) :
    ∃ col : α → Fin 6, ∀ x ∈ U, ∀ y ∈ U, adj x y → col x ≠ col y := by
  -- Helper: if we have a partition of U into <= 6 independent sets (via 2-matching or K_3 in complement)
  by_cases hm2 : ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, ∃ d ∈ U,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ ¬ adj a b ∧ ¬ adj c d
  · obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, hnab, hncd⟩ := hm2
    let R := U \ {a, b, c, d}
    have h4sub : ({a, b, c, d} : Finset α) ⊆ U := by
      intro x hx; rcases (show x = a ∨ x = b ∨ x = c ∨ x = d by simpa using hx) with rfl | rfl | rfl | rfl <;> assumption
    have h4card : ({a, b, c, d} : Finset α).card = 4 := by
      rw [card_insert_of_notMem (by simp [hab, hac, had]),
          card_insert_of_notMem (by simp [hbc, hbd]),
          card_pair hcd]
    have hR4 : R.card = 4 := by rw [card_sdiff_of_subset h4sub, hU8, h4card]
    obtain ⟨f, hf⟩ := exists_inj_fin R (by omega)
    refine ⟨fun x => if x = a ∨ x = b then 0 else if x = c ∨ x = d then 1 else
        ⟨(f x).val + 2, by have := (f x).isLt; omega⟩, ?_⟩
    intro x hx y hy hxy heq
    have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
    by_cases hx1 : x = a ∨ x = b
    · by_cases hy1 : y = a ∨ y = b
      · rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
        · exact hne rfl
        · exact hnab hxy
        · exact hnab (hsym _ _ hxy)
        · exact hne rfl
      · simp only [hx1, hy1, ↓reduceIte] at heq
        split_ifs at heq <;> simp [Fin.ext_iff] at heq
    · by_cases hx2 : x = c ∨ x = d
      · by_cases hy1 : y = a ∨ y = b
        · simp only [hx1, hx2, hy1, ↓reduceIte] at heq; exact absurd heq (by decide)
        · by_cases hy2 : y = c ∨ y = d
          · rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
            · exact hne rfl
            · exact hncd hxy
            · exact hncd (hsym _ _ hxy)
            · exact hne rfl
          · simp only [hx1, hx2, hy1, hy2, ↓reduceIte, Fin.ext_iff] at heq; omega
      · by_cases hy1 : y = a ∨ y = b
        · simp only [hx1, hx2, hy1, ↓reduceIte, Fin.ext_iff] at heq; omega
        · by_cases hy2 : y = c ∨ y = d
          · simp only [hx1, hx2, hy1, hy2, ↓reduceIte, Fin.ext_iff] at heq; omega
          · simp only [hx1, hx2, hy1, hy2, ↓reduceIte, Fin.ext_iff] at heq
            have hxR : x ∈ R := mem_sdiff.mpr ⟨hx, by push Not at hx1 hx2; simp [hx1.1, hx1.2, hx2.1, hx2.2]⟩
            have hyR : y ∈ R := mem_sdiff.mpr ⟨hy, by push Not at hy1 hy2; simp [hy1.1, hy1.2, hy2.1, hy2.2]⟩
            exact hne (hf hxR hyR (Fin.ext (by omega)))
  · by_cases hk3 : ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ adj a b ∧ ¬ adj a c ∧ ¬ adj b c
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hnab, hnac, hnbc⟩ := hk3
      let R := U \ {a, b, c}
      have h3sub : ({a, b, c} : Finset α) ⊆ U := by
        intro x hx; rcases (show x = a ∨ x = b ∨ x = c by simpa using hx) with rfl | rfl | rfl <;> assumption
      have h3card : ({a, b, c} : Finset α).card = 3 := by
        rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
      have hR5 : R.card = 5 := by rw [card_sdiff_of_subset h3sub, hU8, h3card]
      obtain ⟨f, hf⟩ := exists_inj_fin R (by omega)
      refine ⟨fun x => if x = a ∨ x = b ∨ x = c then 0 else
          ⟨(f x).val + 1, by have := (f x).isLt; omega⟩, ?_⟩
      intro x hx y hy hxy heq
      have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
      by_cases hx1 : x = a ∨ x = b ∨ x = c
      · by_cases hy1 : y = a ∨ y = b ∨ y = c
        · rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
          · exact hne rfl
          · exact hnab hxy
          · exact hnac hxy
          · exact hnab (hsym _ _ hxy)
          · exact hne rfl
          · exact hnbc hxy
          · exact hnac (hsym _ _ hxy)
          · exact hnbc (hsym _ _ hxy)
          · exact hne rfl
        · simp only [hx1, hy1, ↓reduceIte, Fin.ext_iff] at heq; omega
      · by_cases hy1 : y = a ∨ y = b ∨ y = c
        · simp only [hx1, hy1, ↓reduceIte, Fin.ext_iff] at heq; omega
        · simp only [hx1, hy1, ↓reduceIte, Fin.ext_iff] at heq
          have hxR : x ∈ R := mem_sdiff.mpr ⟨hx, by push Not at hx1; simp [hx1.1, hx1.2.1, hx1.2.2]⟩
          have hyR : y ∈ R := mem_sdiff.mpr ⟨hy, by push Not at hy1; simp [hy1.1, hy1.2.1, hy1.2.2]⟩
          exact hne (hf hxR hyR (Fin.ext (by omega)))
    · -- No 2-matching and no K_3 in complement => all non-edges share a vertex v0 => U \ {v0} is K_7!
      exfalso
      by_cases he : ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ ¬ adj u v
      · obtain ⟨u, hu, v, hv, huv, hnuv⟩ := he
        -- Every other non-edge must hit u or v. Can there be a non-edge hitting u and another hitting v?
        by_cases hu_other : ∃ w ∈ U, w ≠ u ∧ w ≠ v ∧ ¬ adj u w
        · obtain ⟨w, hw, hwu, hwv, hnuw⟩ := hu_other
          -- Every non-edge in U must contain u!
          apply hno7 (U.erase u) (erase_subset u U) (by rw [card_erase_of_mem hu, hU8])
          intro x hx y hy hxy
          by_contra hnxy
          obtain ⟨hxu, hxU⟩ := mem_erase.mp hx
          obtain ⟨hyu, hyU⟩ := mem_erase.mp hy
          -- Neither x nor y is u. If neither is v, {u,v} and {x,y} is a 2-matching!
          by_cases hxv : x = v
          · by_cases hyw : y = w
            · exact hk3 ⟨u, hu, v, hv, w, hw, huv, hwu.symm, hwv.symm, hnuv, hnuw, hxv ▸ hyw ▸ hnxy⟩
            · exact hm2 ⟨u, hu, w, hw, v, hv, y, hyU, hwu.symm, huv, hyu.symm, hwv, Ne.symm hyw, hxv ▸ hxy, hnuw, hxv ▸ hnxy⟩
          · by_cases hyv : y = v
            · by_cases hxw : x = w
              · exact hk3 ⟨u, hu, v, hv, w, hw, huv, hwu.symm, hwv.symm, hnuv, hnuw, fun h => hnxy (hyv ▸ hxw ▸ hsym _ _ h)⟩
              · exact hm2 ⟨u, hu, w, hw, v, hv, x, hxU, hwu.symm, huv, hxu.symm, hwv, Ne.symm hxw, Ne.symm (hyv ▸ hxy), hnuw, fun h => hnxy (hyv ▸ hsym _ _ h)⟩
            · exact hm2 ⟨u, hu, v, hv, x, hxU, y, hyU, huv, hxu.symm, hyu.symm, Ne.symm hxv, Ne.symm hyv, hxy, hnuv, hnxy⟩
        · -- No non-edge on u except {u, v}, so U \ {v} is a K_7!
          apply hno7 (U.erase v) (erase_subset v U) (by rw [card_erase_of_mem hv, hU8])
          intro x hx y hy hxy
          by_contra hnxy
          obtain ⟨hxv, hxU⟩ := mem_erase.mp hx
          obtain ⟨hyv, hyU⟩ := mem_erase.mp hy
          by_cases hxu : x = u
          · exact hu_other ⟨y, hyU, Ne.symm (hxu ▸ hxy), hyv, hxu ▸ hnxy⟩
          · by_cases hyu : y = u
            · exact hu_other ⟨x, hxU, hxu, hxv, fun h => hnxy (hyu ▸ hsym _ _ h)⟩
            · exact hm2 ⟨u, hu, v, hv, x, hxU, y, hyU, huv, Ne.symm hxu, Ne.symm hyu, hxv.symm, hyv.symm, hxy, hnuv, hnxy⟩
      · -- U is a K_8, pick any u ∈ U, U.erase u is K_7
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < U.card)
        apply hno7 (U.erase u) (erase_subset u U) (by rw [card_erase_of_mem hu, hU8])
        intro x hx y hy hxy
        by_contra hnxy
        exact he ⟨x, mem_of_mem_erase hx, y, mem_of_mem_erase hy, hxy, hnxy⟩

-- Graph-theoretic 6-coloring of 9 vertices with no K_7 and <= 3 universal vertices
set_option maxHeartbeats 600000 in
private lemma col6_of_nine_no_K7_no_4univ {α : Type*} (U : Finset α) (hU9 : U.card = 9)
    (adj : α → α → Prop) (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (hno7 : ∀ K ⊆ U, K.card = 7 → ¬ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → adj a b)
    (hno4 : (∀ x ∈ U, 6 ≤ (U.filter fun y => adj x y).card) →
      (U.filter fun x => (U.filter fun y => adj x y).card = 8).card ≤ 3) :
    ∃ col : α → Fin 6, ∀ x ∈ U, ∀ y ∈ U, adj x y → col x ≠ col y := by
  -- Step 1: if any vertex has deg <= 5, erase it and extend 6-coloring of 8 vertices
  by_cases hlow : ∃ u ∈ U, (U.filter fun y => adj u y).card ≤ 5
  · obtain ⟨u, hu, hdeg⟩ := hlow
    have hno7' : ∀ K ⊆ U.erase u, K.card = 7 → ¬ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → adj a b :=
      fun K hK => hno7 K (hK.trans (erase_subset u U))
    obtain ⟨col0, hcol0⟩ := col6_of_eight_no_K7 (U.erase u) (by rw [card_erase_of_mem hu, hU9]) adj hsym hirr hno7'
    let usedC := (U.filter fun y => adj u y).image col0
    have hlt : usedC.card < (univ : Finset (Fin 6)).card := by
      have h1 : usedC.card ≤ (U.filter fun y => adj u y).card := card_image_le
      simp only [card_univ, Fintype.card_fin]; omega
    obtain ⟨cu, _, hcu⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨fun x => if x = u then cu else col0 x, ?_⟩
    intro x hx y hy hxy
    have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
    by_cases hxu : x = u
    · subst hxu
      simp only [↓reduceIte, hne.symm]
      intro heq
      exact hcu (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩, heq.symm⟩)
    · by_cases hyu : y = u
      · subst hyu
        simp only [hxu, ↓reduceIte]
        intro heq
        exact hcu (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hsym _ _ hxy⟩, heq⟩)
      · simp only [hxu, hyu, ↓reduceIte]
        exact hcol0 x (mem_erase.mpr ⟨hxu, hx⟩) y (mem_erase.mpr ⟨hyu, hy⟩) hxy
  · -- Step 2: every vertex has deg >= 6, so non-degree <= 2
    push Not at hlow
    let nonadj (x y : α) : Prop := x ≠ y ∧ ¬ adj x y
    have hnsym : ∀ x y, nonadj x y → nonadj y x := fun x y ⟨hne, hna⟩ => ⟨hne.symm, fun h => hna (hsym _ _ h)⟩
    have hndeg_le2 : ∀ u ∈ U, (U.filter fun y => nonadj u y).card ≤ 2 := by
      intro u hu
      have hpart : (U.erase u).card =
          ((U.erase u).filter fun y => adj u y).card + ((U.erase u).filter fun y => ¬ adj u y).card :=
        (card_filter_add_card_filter_not (s := U.erase u) (p := fun y => adj u y)).symm
      have heq1 : (U.erase u).filter (fun y => adj u y) = U.filter (fun y => adj u y) := by
        ext y; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, hy⟩, ha⟩ => ⟨hy, ha⟩, fun ⟨hy, ha⟩ => ⟨⟨fun h => hirr u (h ▸ ha), hy⟩, ha⟩⟩
      have heq2 : (U.erase u).filter (fun y => ¬ adj u y) = U.filter (fun y => nonadj u y) := by
        ext y; simp only [mem_filter, mem_erase, nonadj]
        exact ⟨fun ⟨⟨hne, hy⟩, hna⟩ => ⟨hy, hne.symm, hna⟩, fun ⟨hy, hne, hna⟩ => ⟨⟨hne.symm, hy⟩, hna⟩⟩
      rw [heq1, heq2, card_erase_of_mem hu, hU9] at hpart
      have := hlow u hu; omega
    -- Check 3-matching in G^c
    by_cases hm3 : ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, ∃ d ∈ U, ∃ e ∈ U, ∃ f ∈ U,
        ({a, b, c, d, e, f} : Finset α).card = 6 ∧ nonadj a b ∧ nonadj c d ∧ nonadj e f
    · obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, f, hf, h6, hnab, hncd, hnef⟩ := hm3
      have h6sub : ({a, b, c, d, e, f} : Finset α) ⊆ U := by
        intro x hx
        rcases (show x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f by simpa using hx) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      let R := U \ {a, b, c, d, e, f}
      have hR3 : R.card = 3 := by rw [card_sdiff_of_subset h6sub, hU9, h6]
      obtain ⟨g, hg⟩ := exists_inj_fin R (by omega)
      refine ⟨fun x => if x = a ∨ x = b then 0 else if x = c ∨ x = d then 1 else if x = e ∨ x = f then 2 else
          ⟨(g x).val + 3, by have := (g x).isLt; omega⟩, ?_⟩
      intro x hx y hy hxy heq
      have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
      by_cases hx1 : x = a ∨ x = b
      · by_cases hy1 : y = a ∨ y = b
        · rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
          · exact hne rfl
          · exact hnab.2 hxy
          · exact hnab.2 (hsym _ _ hxy)
          · exact hne rfl
        · simp only [hx1, hy1, ↓reduceIte] at heq
          split_ifs at heq <;> simp [Fin.ext_iff] at heq
      · by_cases hx2 : x = c ∨ x = d
        · by_cases hy1 : y = a ∨ y = b
          · simp only [hx1, hx2, hy1, ↓reduceIte] at heq; exact absurd heq (by decide)
          · by_cases hy2 : y = c ∨ y = d
            · rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
              · exact hne rfl
              · exact hncd.2 hxy
              · exact hncd.2 (hsym _ _ hxy)
              · exact hne rfl
            · simp only [hx1, hx2, hy1, hy2, ↓reduceIte] at heq
              split_ifs at heq <;> simp [Fin.ext_iff] at heq
        · by_cases hx3 : x = e ∨ x = f
          · by_cases hy1 : y = a ∨ y = b
            · simp only [hx1, hx2, hx3, hy1, ↓reduceIte] at heq; exact absurd heq (by decide)
            · by_cases hy2 : y = c ∨ y = d
              · simp only [hx1, hx2, hx3, hy1, hy2, ↓reduceIte] at heq; exact absurd heq (by decide)
              · by_cases hy3 : y = e ∨ y = f
                · rcases hx3 with rfl | rfl <;> rcases hy3 with rfl | rfl
                  · exact hne rfl
                  · exact hnef.2 hxy
                  · exact hnef.2 (hsym _ _ hxy)
                  · exact hne rfl
                · simp only [hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceIte, Fin.ext_iff] at heq; omega
          · by_cases hy1 : y = a ∨ y = b
            · simp only [hx1, hx2, hx3, hy1, ↓reduceIte, Fin.ext_iff] at heq; omega
            · by_cases hy2 : y = c ∨ y = d
              · simp only [hx1, hx2, hx3, hy1, hy2, ↓reduceIte, Fin.ext_iff] at heq; omega
              · by_cases hy3 : y = e ∨ y = f
                · simp only [hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceIte, Fin.ext_iff] at heq; omega
                · simp only [hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceIte, Fin.ext_iff] at heq
                  have hxR : x ∈ R := mem_sdiff.mpr ⟨hx, by push Not at hx1 hx2 hx3; simp [hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2]⟩
                  have hyR : y ∈ R := mem_sdiff.mpr ⟨hy, by push Not at hy1 hy2 hy3; simp [hy1.1, hy1.2, hy2.1, hy2.2, hy3.1, hy3.2]⟩
                  exact hne (hg hxR hyR (Fin.ext (by omega)))
    · -- Check K_3 + K_2 in G^c
      by_cases hk32 : ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, ∃ d ∈ U, ∃ e ∈ U,
          ({a, b, c, d, e} : Finset α).card = 5 ∧ nonadj a b ∧ nonadj a c ∧ nonadj b c ∧ nonadj d e
      · obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, h5, hnab, hnac, hnbc, hnde⟩ := hk32
        have h5sub : ({a, b, c, d, e} : Finset α) ⊆ U := by
          intro x hx
          rcases (show x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e by simpa using hx) with
            rfl | rfl | rfl | rfl | rfl <;> assumption
        let R := U \ {a, b, c, d, e}
        have hR4 : R.card = 4 := by rw [card_sdiff_of_subset h5sub, hU9, h5]
        obtain ⟨g, hg⟩ := exists_inj_fin R (by omega)
        refine ⟨fun x => if x = a ∨ x = b ∨ x = c then 0 else if x = d ∨ x = e then 1 else
            ⟨(g x).val + 2, by have := (g x).isLt; omega⟩, ?_⟩
        intro x hx y hy hxy heq
        have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
        by_cases hx1 : x = a ∨ x = b ∨ x = c
        · by_cases hy1 : y = a ∨ y = b ∨ y = c
          · rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
            · exact hne rfl
            · exact hnab.2 hxy
            · exact hnac.2 hxy
            · exact hnab.2 (hsym _ _ hxy)
            · exact hne rfl
            · exact hnbc.2 hxy
            · exact hnac.2 (hsym _ _ hxy)
            · exact hnbc.2 (hsym _ _ hxy)
            · exact hne rfl
          · simp only [hx1, hy1, ↓reduceIte] at heq
            split_ifs at heq <;> simp [Fin.ext_iff] at heq
        · by_cases hx2 : x = d ∨ x = e
          · by_cases hy1 : y = a ∨ y = b ∨ y = c
            · simp only [hx1, hx2, hy1, ↓reduceIte] at heq; exact absurd heq (by decide)
            · by_cases hy2 : y = d ∨ y = e
              · rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
                · exact hne rfl
                · exact hnde.2 hxy
                · exact hnde.2 (hsym _ _ hxy)
                · exact hne rfl
              · simp only [hx1, hx2, hy1, hy2, ↓reduceIte, Fin.ext_iff] at heq; omega
          · by_cases hy1 : y = a ∨ y = b ∨ y = c
            · simp only [hx1, hx2, hy1, ↓reduceIte, Fin.ext_iff] at heq; omega
            · by_cases hy2 : y = d ∨ y = e
              · simp only [hx1, hx2, hy1, hy2, ↓reduceIte, Fin.ext_iff] at heq; omega
              · simp only [hx1, hx2, hy1, hy2, ↓reduceIte, Fin.ext_iff] at heq
                have hxR : x ∈ R := mem_sdiff.mpr ⟨hx, by push Not at hx1 hx2; simp [hx1.1, hx1.2.1, hx1.2.2, hx2.1, hx2.2]⟩
                have hyR : y ∈ R := mem_sdiff.mpr ⟨hy, by push Not at hy1 hy2; simp [hy1.1, hy1.2.1, hy1.2.2, hy2.1, hy2.2]⟩
                exact hne (hg hxR hyR (Fin.ext (by omega)))
      · -- Derive contradiction with hno7!
        exfalso
        let S := U.filter fun x => (U.filter fun y => nonadj x y).Nonempty
        have hU_S : U \ S ⊆ U.filter fun x => (U.filter fun y => adj x y).card = 8 := by
          intro x hx
          obtain ⟨hxU, hxS⟩ := mem_sdiff.mp hx
          refine mem_filter.mpr ⟨hxU, ?_⟩
          have h0 : (U.filter fun y => nonadj x y).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]
            intro y hy; exact hxS (mem_filter.mpr ⟨hxU, ⟨y, hy⟩⟩)
          have hpart : (U.erase x).card =
              ((U.erase x).filter fun y => adj x y).card + ((U.erase x).filter fun y => ¬ adj x y).card :=
            (card_filter_add_card_filter_not (s := U.erase x) (p := fun y => adj x y)).symm
          have heq1 : (U.erase x).filter (fun y => adj x y) = U.filter (fun y => adj x y) := by
            ext y; simp only [mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, hy⟩, ha⟩ => ⟨hy, ha⟩, fun ⟨hy, ha⟩ => ⟨⟨fun h => hirr x (h ▸ ha), hy⟩, ha⟩⟩
          have heq2 : (U.erase x).filter (fun y => ¬ adj x y) = U.filter (fun y => nonadj x y) := by
            ext y; simp only [mem_filter, mem_erase, nonadj]
            exact ⟨fun ⟨⟨hne, hy⟩, hna⟩ => ⟨hy, hne.symm, hna⟩, fun ⟨hy, hne, hna⟩ => ⟨⟨hne.symm, hy⟩, hna⟩⟩
          rw [heq1, heq2, card_erase_of_mem hxU, hU9, h0] at hpart; omega
        have hS_ge6 : 6 ≤ S.card := by
          have h1 := card_le_card hU_S
          have h4 := hno4 hlow
          have h2 := card_sdiff_of_subset (filter_subset (fun x => (U.filter fun y => nonadj x y).Nonempty) U)
          change (U \ S).card = U.card - S.card at h2
          omega
        -- Find a 2-matching in S!
        obtain ⟨x1, hx1S⟩ := card_pos.mp (by omega : 0 < S.card)
        obtain ⟨hx1U, ⟨y1, hy1f⟩⟩ := mem_filter.mp hx1S
        obtain ⟨hy1U, hn1⟩ := mem_filter.mp hy1f
        let N1 := {x1, y1} ∪ (U.filter fun z => nonadj x1 z) ∪ (U.filter fun z => nonadj y1 z)
        have hN1_le4 : N1.card ≤ 4 := by
          -- x1 in U.filter (nonadj y1), y1 in U.filter (nonadj x1), so N1 = N(x1) ∪ N(y1) has card <= 4!
          have hsub : N1 ⊆ (U.filter fun z => nonadj x1 z) ∪ (U.filter fun z => nonadj y1 z) := by
            intro z hz
            rcases mem_union.mp hz with hz1 | hz2
            · rcases mem_union.mp hz1 with hpair | hnx
              · rcases (show z = x1 ∨ z = y1 by simpa using hpair) with rfl | rfl
                · exact mem_union_right _ (mem_filter.mpr ⟨hx1U, hnsym _ _ hn1⟩)
                · exact mem_union_left _ (mem_filter.mpr ⟨hy1U, hn1⟩)
              · exact mem_union_left _ hnx
            · exact mem_union_right _ hz2
          exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
            have := hndeg_le2 x1 hx1U; have := hndeg_le2 y1 hy1U; omega))
        have hS_m_N1 : (S \ N1).Nonempty := card_pos.mp (by
          have h := card_sdiff_add_card_inter S N1
          have hi := card_le_card (inter_subset_right : S ∩ N1 ⊆ N1)
          omega)
        obtain ⟨x2, hx2SN⟩ := hS_m_N1
        obtain ⟨hx2S, hx2nN⟩ := mem_sdiff.mp hx2SN
        obtain ⟨hx2U, ⟨y2, hy2f⟩⟩ := mem_filter.mp hx2S
        obtain ⟨hy2U, hn2⟩ := mem_filter.mp hy2f
        have hx2_ne_x1 : x2 ≠ x1 := fun h => hx2nN (mem_union_left _ (mem_union_left _ (by simp [h])))
        have hx2_ne_y1 : x2 ≠ y1 := fun h => hx2nN (mem_union_left _ (mem_union_left _ (by simp [h])))
        have hy2_ne_x1 : y2 ≠ x1 := fun h => hx2nN (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx2U, hnsym _ _ (h ▸ hn2)⟩)))
        have hy2_ne_y1 : y2 ≠ y1 := fun h => hx2nN (mem_union_right _ (mem_filter.mpr ⟨hx2U, hnsym _ _ (h ▸ hn2)⟩))
        -- Now {x1, y1, x2, y2} has card 4, and S \ {x1, y1, x2, y2} has >= 2 vertices u, v!
        have h4card : ({x1, y1, x2, y2} : Finset α).card = 4 := by
          rw [card_insert_of_notMem (by simp [hn1.1, hx2_ne_x1.symm, hy2_ne_x1.symm]),
              card_insert_of_notMem (by simp [hx2_ne_y1.symm, hy2_ne_y1.symm]),
              card_pair hn2.1]
        have hSm4 : 2 ≤ (S \ {x1, y1, x2, y2}).card := by
          have h := card_sdiff_add_card_inter S ({x1, y1, x2, y2} : Finset α)
          have hi := card_le_card (inter_subset_right : S ∩ {x1, y1, x2, y2} ⊆ {x1, y1, x2, y2})
          omega
        obtain ⟨u, huSm, v, hvSm, huv⟩ := one_lt_card.mp (by omega : 1 < (S \ {x1, y1, x2, y2}).card)
        obtain ⟨huS, hu4⟩ := mem_sdiff.mp huSm
        obtain ⟨hvS, hv4⟩ := mem_sdiff.mp hvSm
        obtain ⟨huU, ⟨nu, hnu⟩⟩ := mem_filter.mp huS
        obtain ⟨hvU, ⟨nv, hnv⟩⟩ := mem_filter.mp hvS
        have h6card_aux : ∀ p q : α, p ≠ q → p ∉ ({x1, y1, x2, y2} : Finset α) →
            q ∉ ({x1, y1, x2, y2} : Finset α) → ({x1, y1, x2, y2, p, q} : Finset α).card = 6 := by
          intro p q hpq hp4 hq4
          have heq : ({x1, y1, x2, y2, p, q} : Finset α) = insert p (insert q {x1, y1, x2, y2}) := by
            ext z; simp only [mem_insert, mem_singleton]
            exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
          rw [heq, card_insert_of_notMem (by simp [hpq, hp4]), card_insert_of_notMem hq4, h4card]
        -- Any w ∈ S \ {x1,y1,x2,y2} has ALL its nonadj neighbors inside {x1,y1,x2,y2}!
        have hnbr_in4 : ∀ w ∈ U, w ∉ ({x1, y1, x2, y2} : Finset α) →
            ∀ z ∈ U, nonadj w z → z ∈ ({x1, y1, x2, y2} : Finset α) := by
          intro w hwU hw4 z hzU hnwz
          by_contra hz4
          exact hm3 ⟨x1, hx1U, y1, hy1U, x2, hx2U, y2, hy2U, w, hwU, z, hzU,
            h6card_aux w z hnwz.1 hw4 hz4, hn1, hn2, hnwz⟩
        have hnu4 : nu ∈ ({x1, y1, x2, y2} : Finset α) := hnbr_in4 u huU hu4 nu (mem_filter.mp hnu).1 (mem_filter.mp hnu).2
        have hnv4 : nv ∈ ({x1, y1, x2, y2} : Finset α) := hnbr_in4 v hvU hv4 nv (mem_filter.mp hnv).1 (mem_filter.mp hnv).2
        -- Helper: given a1,b1,a2,b2 permutation of x1,y1,x2,y2 with nonadj a1 b1, nonadj a2 b2, nonadj u a1, nonadj v a2,
        -- derive False!
        have hkill : ∀ a1 b1 a2 b2 : α,
            a1 ∈ U → b1 ∈ U → a2 ∈ U → b2 ∈ U →
            ({a1, b1, a2, b2} : Finset α) = {x1, y1, x2, y2} →
            nonadj a1 b1 → nonadj a2 b2 → nonadj u a1 → nonadj v a2 → False := by
          intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hset hna1 hna2 hnua1 hnva2
          have h4c' : ({a1, b1, a2, b2} : Finset α).card = 4 := hset.symm ▸ h4card
          have ha12 : a1 ≠ a2 := by
            intro h; subst h
            have heq : ({a1, b1, a1, b2} : Finset α) = {a1, b1, b2} := by
              ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩
            rw [heq] at h4c'
            have h1 := card_insert_le a1 {b1, b2}
            have h2 := card_insert_le b1 {b2}
            simp at h2; omega
          have h6perm : ∀ p q : α, p ≠ q → p ∉ ({a1, b1, a2, b2} : Finset α) →
              q ∉ ({a1, b1, a2, b2} : Finset α) → ({a1, b1, a2, b2, p, q} : Finset α).card = 6 := by
            intro p q hpq hp hq
            have heq : ({a1, b1, a2, b2, p, q} : Finset α) = insert p (insert q {a1, b1, a2, b2}) := by
              ext z; simp only [mem_insert, mem_singleton]
              exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
            rw [heq, card_insert_of_notMem (by simp [hpq, hp]), card_insert_of_notMem hq, h4c']
          have hu4' : u ∉ ({a1, b1, a2, b2} : Finset α) := hset.symm ▸ hu4
          have hv4' : v ∉ ({a1, b1, a2, b2} : Finset α) := hset.symm ▸ hv4
          -- Check that {u, v, b1, b2} is a 4-clique in adj!
          have hn_uv : ¬ nonadj u v := fun h =>
            hm3 ⟨a1, ha1, b1, hb1, a2, ha2, b2, hb2, u, huU, v, hvU, h6perm u v huv hu4' hv4', hna1, hna2, h⟩
          have hn_b1b2 : ¬ nonadj b1 b2 := fun h => by
            have h6' : ({u, a1, b1, b2, a2, v} : Finset α).card = 6 := by
              have heq : ({u, a1, b1, b2, a2, v} : Finset α) = {a1, b1, a2, b2, u, v} := by
                ext z; simp only [mem_insert, mem_singleton]
                exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
              rw [heq]; exact h6perm u v huv hu4' hv4'
            exact hm3 ⟨u, huU, a1, ha1, b1, hb1, b2, hb2, a2, ha2, v, hvU, h6', hnua1, h, hnsym _ _ hnva2⟩
          have hn_ub2 : ¬ nonadj u b2 := fun h => by
            have h6' : ({a1, b1, u, b2, v, a2} : Finset α).card = 6 := by
              have heq : ({a1, b1, u, b2, v, a2} : Finset α) = {a1, b1, a2, b2, u, v} := by
                ext z; simp only [mem_insert, mem_singleton]
                exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
              rw [heq]; exact h6perm u v huv hu4' hv4'
            exact hm3 ⟨a1, ha1, b1, hb1, u, huU, b2, hb2, v, hvU, a2, ha2, h6', hna1, h, hnva2⟩
          have hn_vb1 : ¬ nonadj v b1 := fun h => by
            have h6' : ({u, a1, v, b1, a2, b2} : Finset α).card = 6 := by
              have heq : ({u, a1, v, b1, a2, b2} : Finset α) = {a1, b1, a2, b2, u, v} := by
                ext z; simp only [mem_insert, mem_singleton]
                exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
              rw [heq]; exact h6perm u v huv hu4' hv4'
            exact hm3 ⟨u, huU, a1, ha1, v, hvU, b1, hb1, a2, ha2, b2, hb2, h6', hnua1, h, hna2⟩
          have hn_ub1 : ¬ nonadj u b1 := fun h => by
            have h5' : ({u, a1, b1, a2, b2} : Finset α).card = 5 := by
              rw [card_insert_of_notMem hu4', h4c']
            exact hk32 ⟨u, huU, a1, ha1, b1, hb1, a2, ha2, b2, hb2, h5', hnua1, h, hna1, hna2⟩
          have hn_vb2 : ¬ nonadj v b2 := fun h => by
            have h5' : ({v, a2, b2, a1, b1} : Finset α).card = 5 := by
              have heq : ({v, a2, b2, a1, b1} : Finset α) = insert v {a1, b1, a2, b2} := by
                ext z; simp only [mem_insert, mem_singleton]
                exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl) <;> simp⟩
              rw [heq, card_insert_of_notMem hv4', h4c']
            exact hk32 ⟨v, hvU, a2, ha2, b2, hb2, a1, ha1, b1, hb1, h5', hnva2, h, hna2, hna1⟩
          -- Prove every w ∈ U \ {a1, b1, a2, b2, u, v} is isolated in G^c (w ∉ S)!
          have hisol : ∀ w ∈ U \ {a1, b1, a2, b2, u, v}, ∀ z ∈ U, ¬ nonadj w z := by
            intro w hw z hz hnwz
            obtain ⟨hwU, hwn6⟩ := mem_sdiff.mp hw
            have hw4' : w ∉ ({a1, b1, a2, b2} : Finset α) := fun h =>
              hwn6 (by
                simp only [mem_insert, mem_singleton] at h ⊢
                rcases h with rfl | rfl | rfl | rfl <;> simp)
            have hwu : w ≠ u := fun h => hwn6 (by simp [h])
            have hwv : w ≠ v := fun h => hwn6 (by simp [h])
            have hz4' : z ∈ ({a1, b1, a2, b2} : Finset α) := hset ▸ hnbr_in4 w hwU (hset ▸ hw4') z hz hnwz
            rcases (show z = a1 ∨ z = b1 ∨ z = a2 ∨ z = b2 by simpa using hz4') with hz_eq | hz_eq | hz_eq | hz_eq
            · rw [hz_eq] at hnwz
              have h3 : ({b1, u, w} : Finset α).card ≤ (U.filter fun t => nonadj a1 t).card := by
                refine card_le_card fun t ht => ?_
                rcases (show t = b1 ∨ t = u ∨ t = w by simpa using ht) with ht_eq | ht_eq | ht_eq
                · rw [ht_eq]; exact mem_filter.mpr ⟨hb1, hna1⟩
                · rw [ht_eq]; exact mem_filter.mpr ⟨huU, hnsym _ _ hnua1⟩
                · rw [ht_eq]; exact mem_filter.mpr ⟨hwU, hnsym _ _ hnwz⟩
              have hb1u : b1 ≠ u := fun h => hu4' (by simp [h])
              have hb1w : b1 ≠ w := fun h => hw4' (by simp [h])
              rw [card_insert_of_notMem (by simp [hb1u, hb1w]), card_pair hwu.symm] at h3
              have := hndeg_le2 a1 ha1; omega
            · rw [hz_eq] at hnwz
              have h6' : ({u, a1, w, b1, a2, b2} : Finset α).card = 6 := by
                have heq : ({u, a1, w, b1, a2, b2} : Finset α) = {a1, b1, a2, b2, u, w} := by
                  ext t; simp only [mem_insert, mem_singleton]
                  exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
                rw [heq]; exact h6perm u w hwu.symm hu4' hw4'
              exact hm3 ⟨u, huU, a1, ha1, w, hwU, b1, hb1, a2, ha2, b2, hb2, h6', hnua1, hnwz, hna2⟩
            · rw [hz_eq] at hnwz
              have h3 : ({b2, v, w} : Finset α).card ≤ (U.filter fun t => nonadj a2 t).card := by
                refine card_le_card fun t ht => ?_
                rcases (show t = b2 ∨ t = v ∨ t = w by simpa using ht) with ht_eq | ht_eq | ht_eq
                · rw [ht_eq]; exact mem_filter.mpr ⟨hb2, hna2⟩
                · rw [ht_eq]; exact mem_filter.mpr ⟨hvU, hnsym _ _ hnva2⟩
                · rw [ht_eq]; exact mem_filter.mpr ⟨hwU, hnsym _ _ hnwz⟩
              have hb2v : b2 ≠ v := fun h => hv4' (by simp [h])
              have hb2w : b2 ≠ w := fun h => hw4' (by simp [h])
              rw [card_insert_of_notMem (by simp [hb2v, hb2w]), card_pair hwv.symm] at h3
              have := hndeg_le2 a2 ha2; omega
            · rw [hz_eq] at hnwz
              have h6' : ({v, a2, w, b2, a1, b1} : Finset α).card = 6 := by
                have heq : ({v, a2, w, b2, a1, b1} : Finset α) = {a1, b1, a2, b2, v, w} := by
                  ext t; simp only [mem_insert, mem_singleton]
                  exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
                rw [heq]; exact h6perm v w hwv.symm hv4' hw4'
              exact hm3 ⟨v, hvU, a2, ha2, w, hwU, b2, hb2, a1, ha1, b1, hb1, h6', hnva2, hnwz, hna1⟩
          -- Now K = U \ {a1, a2} has card 7 and is a K_7!
          let K := U \ {a1, a2}
          have hK7 : K.card = 7 := by
            rw [card_sdiff_of_subset (by intro z hz; rcases (show z = a1 ∨ z = a2 by simpa using hz) with rfl | rfl <;> assumption),
                hU9, card_pair ha12]
          apply hno7 K sdiff_subset hK7
          intro p hp q hq hpq
          by_contra hnpq
          have hpU := (mem_sdiff.mp hp).1
          have hqU := (mem_sdiff.mp hq).1
          have hna : nonadj p q := ⟨hpq, hnpq⟩
          by_cases hp6 : p ∈ ({a1, b1, a2, b2, u, v} : Finset α)
          · by_cases hq6 : q ∈ ({a1, b1, a2, b2, u, v} : Finset α)
            · have hp4 : p = b1 ∨ p = b2 ∨ p = u ∨ p = v := by
                have hpa : p ≠ a1 ∧ p ≠ a2 := by simpa using (mem_sdiff.mp hp).2
                simp only [mem_insert, mem_singleton] at hp6
                rcases hp6 with rfl | rfl | rfl | rfl | rfl | rfl
                · exact absurd rfl hpa.1
                · exact Or.inl rfl
                · exact absurd rfl hpa.2
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
              have hq4 : q = b1 ∨ q = b2 ∨ q = u ∨ q = v := by
                have hqa : q ≠ a1 ∧ q ≠ a2 := by simpa using (mem_sdiff.mp hq).2
                simp only [mem_insert, mem_singleton] at hq6
                rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl
                · exact absurd rfl hqa.1
                · exact Or.inl rfl
                · exact absurd rfl hqa.2
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr rfl))
              rcases hp4 with rfl | rfl | rfl | rfl <;> rcases hq4 with rfl | rfl | rfl | rfl
              · exact hpq rfl
              · exact hn_b1b2 hna
              · exact hn_ub1 (hnsym _ _ hna)
              · exact hn_vb1 (hnsym _ _ hna)
              · exact hn_b1b2 (hnsym _ _ hna)
              · exact hpq rfl
              · exact hn_ub2 (hnsym _ _ hna)
              · exact hn_vb2 (hnsym _ _ hna)
              · exact hn_ub1 hna
              · exact hn_ub2 hna
              · exact hpq rfl
              · exact hn_uv hna
              · exact hn_vb1 hna
              · exact hn_vb2 hna
              · exact hn_uv (hnsym _ _ hna)
              · exact hpq rfl
            · exact hisol q (mem_sdiff.mpr ⟨hqU, hq6⟩) p hpU (hnsym _ _ hna)
          · exact hisol p (mem_sdiff.mpr ⟨hpU, hp6⟩) q hqU hna
        -- Dispatch nu, nv ∈ {x1, y1, x2, y2} into hkill (or deg>=3 / 3-matching)
        have hnu_na : nonadj u nu := (mem_filter.mp hnu).2
        have hnv_na : nonadj v nv := (mem_filter.mp hnv).2
        -- Helper: u and v cannot BOTH hit {x1, y1} (same vertex -> deg>=3; different -> 3-matching!)
        have hsame_pair : ∀ a1 b1 a2 b2 : α,
            a1 ∈ U → b1 ∈ U → a2 ∈ U → b2 ∈ U →
            ({a1, b1, a2, b2} : Finset α) = {x1, y1, x2, y2} →
            nonadj a1 b1 → nonadj a2 b2 → nonadj u a1 → ¬ (nonadj v a1 ∨ nonadj v b1) := by
          intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hset hna1 hna2 hnua1 hv_hit
          have h4c' : ({a1, b1, a2, b2} : Finset α).card = 4 := hset.symm ▸ h4card
          have hu4' : u ∉ ({a1, b1, a2, b2} : Finset α) := hset.symm ▸ hu4
          have hv4' : v ∉ ({a1, b1, a2, b2} : Finset α) := hset.symm ▸ hv4
          rcases hv_hit with hnva1 | hnvb1
          · have h3 : ({b1, u, v} : Finset α).card ≤ (U.filter fun t => nonadj a1 t).card := by
              refine card_le_card fun t ht => ?_
              rcases (show t = b1 ∨ t = u ∨ t = v by simpa using ht) with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨hb1, hna1⟩
              · exact mem_filter.mpr ⟨huU, hnsym _ _ hnua1⟩
              · exact mem_filter.mpr ⟨hvU, hnsym _ _ hnva1⟩
            have hb1u : b1 ≠ u := fun h => hu4' (by simp [h])
            have hb1v : b1 ≠ v := fun h => hv4' (by simp [h])
            rw [card_insert_of_notMem (by simp [hb1u, hb1v]), card_pair huv] at h3
            have := hndeg_le2 a1 ha1; omega
          · have h6' : ({u, a1, v, b1, a2, b2} : Finset α).card = 6 := by
              have heq : ({u, a1, v, b1, a2, b2} : Finset α) = insert u (insert v {a1, b1, a2, b2}) := by
                ext t; simp only [mem_insert, mem_singleton]
                exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
              rw [heq, card_insert_of_notMem (by simp [huv, hu4']), card_insert_of_notMem hv4', h4c']
            exact hm3 ⟨u, huU, a1, ha1, v, hvU, b1, hb1, a2, ha2, b2, hb2, h6', hnua1, hnvb1, hna2⟩
        have hperm4 : ∀ p q r s : α, (∀ z, (z = p ∨ z = q ∨ z = r ∨ z = s) ↔ (z = x1 ∨ z = y1 ∨ z = x2 ∨ z = y2)) →
            ({p, q, r, s} : Finset α) = {x1, y1, x2, y2} := by
          intro p q r s h; ext z; simp only [mem_insert, mem_singleton]; exact h z
        have heq_1122 : ({x1, y1, y2, x2} : Finset α) = {x1, y1, x2, y2} := by
          ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        have heq_y1x1 : ({y1, x1, x2, y2} : Finset α) = {x1, y1, x2, y2} := by
          ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        have heq_y1y2 : ({y1, x1, y2, x2} : Finset α) = {x1, y1, x2, y2} := by
          ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        have heq_21 : ({x2, y2, x1, y1} : Finset α) = {x1, y1, x2, y2} := by
          ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        have heq_21b : ({x2, y2, y1, x1} : Finset α) = {x1, y1, x2, y2} := by
          ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        have heq_22 : ({y2, x2, x1, y1} : Finset α) = {x1, y1, x2, y2} := by
          ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        have heq_22b : ({y2, x2, y1, x1} : Finset α) = {x1, y1, x2, y2} := by
          ext z; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        rcases (show nu = x1 ∨ nu = y1 ∨ nu = x2 ∨ nu = y2 by simpa using hnu4) with hnu_eq | hnu_eq | hnu_eq | hnu_eq <;>
        rcases (show nv = x1 ∨ nv = y1 ∨ nv = x2 ∨ nv = y2 by simpa using hnv4) with hnv_eq | hnv_eq | hnv_eq | hnv_eq
        · exact hsame_pair x1 y1 x2 y2 hx1U hy1U hx2U hy2U rfl hn1 hn2 (hnu_eq ▸ hnu_na) (Or.inl (hnv_eq ▸ hnv_na))
        · exact hsame_pair x1 y1 x2 y2 hx1U hy1U hx2U hy2U rfl hn1 hn2 (hnu_eq ▸ hnu_na) (Or.inr (hnv_eq ▸ hnv_na))
        · exact hkill x1 y1 x2 y2 hx1U hy1U hx2U hy2U rfl hn1 hn2 (hnu_eq ▸ hnu_na) (hnv_eq ▸ hnv_na)
        · exact hkill x1 y1 y2 x2 hx1U hy1U hy2U hx2U heq_1122 hn1 (hnsym _ _ hn2) (hnu_eq ▸ hnu_na) (hnv_eq ▸ hnv_na)
        · exact hsame_pair y1 x1 x2 y2 hy1U hx1U hx2U hy2U heq_y1x1 (hnsym _ _ hn1) hn2 (hnu_eq ▸ hnu_na) (Or.inr (hnv_eq ▸ hnv_na))
        · exact hsame_pair y1 x1 x2 y2 hy1U hx1U hx2U hy2U heq_y1x1 (hnsym _ _ hn1) hn2 (hnu_eq ▸ hnu_na) (Or.inl (hnv_eq ▸ hnv_na))
        · exact hkill y1 x1 x2 y2 hy1U hx1U hx2U hy2U heq_y1x1 (hnsym _ _ hn1) hn2 (hnu_eq ▸ hnu_na) (hnv_eq ▸ hnv_na)
        · exact hkill y1 x1 y2 x2 hy1U hx1U hy2U hx2U heq_y1y2 (hnsym _ _ hn1) (hnsym _ _ hn2) (hnu_eq ▸ hnu_na) (hnv_eq ▸ hnv_na)
        · exact hkill x2 y2 x1 y1 hx2U hy2U hx1U hy1U heq_21 hn2 hn1 (hnu_eq ▸ hnu_na) (hnv_eq ▸ hnv_na)
        · exact hkill x2 y2 y1 x1 hx2U hy2U hy1U hx1U heq_21b hn2 (hnsym _ _ hn1) (hnu_eq ▸ hnu_na) (hnv_eq ▸ hnv_na)
        · exact hsame_pair x2 y2 x1 y1 hx2U hy2U hx1U hy1U heq_21 hn2 hn1 (hnu_eq ▸ hnu_na) (Or.inl (hnv_eq ▸ hnv_na))
        · exact hsame_pair x2 y2 x1 y1 hx2U hy2U hx1U hy1U heq_21 hn2 hn1 (hnu_eq ▸ hnu_na) (Or.inr (hnv_eq ▸ hnv_na))
        · exact hkill y2 x2 x1 y1 hy2U hx2U hx1U hy1U heq_22 (hnsym _ _ hn2) hn1 (hnu_eq ▸ hnu_na) (hnv_eq ▸ hnv_na)
        · exact hkill y2 x2 y1 x1 hy2U hx2U hy1U hx1U heq_22b (hnsym _ _ hn2) (hnsym _ _ hn1) (hnu_eq ▸ hnu_na) (hnv_eq ▸ hnv_na)
        · exact hsame_pair y2 x2 x1 y1 hy2U hx2U hx1U hy1U heq_22 (hnsym _ _ hn2) hn1 (hnu_eq ▸ hnu_na) (Or.inr (hnv_eq ▸ hnv_na))
        · exact hsame_pair y2 x2 x1 y1 hy2U hx2U hx1U hy1U heq_22 (hnsym _ _ hn2) hn1 (hnu_eq ▸ hnu_na) (Or.inl (hnv_eq ▸ hnv_na))

-- Now prove m_L = 9, q_L = 1 with 3 distinct ld=1 triples is 6-colorable!
private lemma not_m9_q1_of_three_d1 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {a b c_v : V} {Ta Tb Tc : B}
    (hTaL : Ta ∈ large L) (hTbL : Tb ∈ large L) (hTcL : Tc ∈ large L)
    (hTa3 : Ta.card = 3) (hTb3 : Tb.card = 3) (hTc3 : Tc.card = 3)
    (hTab : Ta ≠ Tb) (hTac : Ta ≠ Tc) (hTbc : Tb ≠ Tc)
    (haT : a ∈ Ta) (hbT : b ∈ Tb) (hcT : c_v ∈ Tc)
    (ha1 : largeDegree L a = 1) (hb1 : largeDegree L b = 1) (hc1 : largeDegree L c_v = 1) :
    10 ≤ (large L).card ∨ 2 ≤ (L.filter fun x => x.card = 4).card := by
  by_contra! hlt
  have hm9 : (large L).card = 9 := by have := QuadFrame.enoughLarge hL; omega
  have hq1 : (L.filter fun x => x.card = 4).card = 1 := by have := one_le_quad_card hL; omega
  let adj : B → B → Prop := fun x y => x ≠ y ∧ (x ∩ y).Nonempty
  have hsym : ∀ x y, adj x y → adj y x := fun x y ⟨hne, z, hz⟩ =>
    ⟨hne.symm, z, by rw [inter_comm]; exact hz⟩
  have hirr : ∀ x, ¬ adj x x := fun x ⟨hne, _⟩ => hne rfl
  -- Step 1: No K_7 in large L!
  have hno7 : ∀ K ⊆ large L, K.card = 7 → ¬ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → adj x y := by
    intro K hKsub hK7 hKclq
    have hhit : Ta ∈ K ∨ Tb ∈ K ∨ Tc ∈ K := by
      by_contra! hno
      have hsub : K ⊆ (large L) \ {Ta, Tb, Tc} := by
        intro x hx
        refine mem_sdiff.mpr ⟨hKsub hx, ?_⟩
        simp only [mem_insert, mem_singleton]; push Not
        exact ⟨fun h => hno.1 (h ▸ hx), fun h => hno.2.1 (h ▸ hx), fun h => hno.2.2 (h ▸ hx)⟩
      have h3sub : ({Ta, Tb, Tc} : S) ⊆ large L := by
        intro x hx; rcases (show x = Ta ∨ x = Tb ∨ x = Tc by simpa using hx) with rfl | rfl | rfl <;> assumption
      have h3c : ({Ta, Tb, Tc} : S).card = 3 := by
        rw [card_insert_of_notMem (by simp [hTab, hTac]), card_pair hTbc]
      have hle := card_le_card hsub
      rw [card_sdiff_of_subset h3sub, hm9, h3c] at hle; omega
    rcases hhit with hTaK | hTbK | hTcK
    · exact no_K7_with_d1 hL hq1 hKsub hK7 (fun x hx y hy hne => (hKclq x hx y hy hne).2) hTaK hTa3 haT ha1
    · exact no_K7_with_d1 hL hq1 hKsub hK7 (fun x hx y hy hne => (hKclq x hx y hy hne).2) hTbK hTb3 hbT hb1
    · exact no_K7_with_d1 hL hq1 hKsub hK7 (fun x hx y hy hne => (hKclq x hx y hy hne).2) hTcK hTc3 hcT hc1
  -- Step 2: Under min_deg >= 6, at most 3 blocks in large L have deg = 8!
  have hno4 : (∀ x ∈ large L, 6 ≤ ((large L).filter fun y => adj x y).card) →
      ((large L).filter fun x => ((large L).filter fun y => adj x y).card = 8).card ≤ 3 := by
    intro hmin6
    by_contra! hgt4
    let K := (large L).filter fun x => ((large L).filter fun y => adj x y).card = 8
    change 4 ≤ K.card at hgt4
    have hK_univ : ∀ k ∈ K, ∀ b ∈ large L, b ≠ k → (k ∩ b).Nonempty := by
      intro k hk b hb hbk
      obtain ⟨hkL, hk8⟩ := mem_filter.mp hk
      have hsub : (large L).filter (fun y => adj k y) ⊆ (large L).erase k := by
        intro y hy; exact mem_erase.mpr ⟨(mem_filter.mp hy).2.1.symm, (mem_filter.mp hy).1⟩
      have heq := eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hkL, hm9, hk8])
      have hb_in : b ∈ (large L).filter (fun y => adj k y) := heq.symm ▸ mem_erase.mpr ⟨hbk, hb⟩
      exact (mem_filter.mp hb_in).2.2
    -- Helper: for any ld=1 triple T = {u, x1, x2}, T ∉ K AND all of K pass through one of x1, x2!
    have hT_conc : ∀ (u : V) (T : B), T ∈ large L → T.card = 3 → u ∈ T → largeDegree L u = 1 →
        T ∉ K ∧ ∃ x ∈ T.erase u, ∀ k ∈ K, x ∈ k := by
      intro u T hTL3 hT3 huT hu1
      have hTL : T ∈ L := (mem_filter.mp hTL3).1
      have hu_only : ∀ b ∈ (large L).erase T, u ∉ b := by
        intro b hb hub
        obtain ⟨hbne, hbL3⟩ := mem_erase.mp hb
        obtain ⟨hbL, hb3⟩ := mem_filter.mp hbL3
        have h2 : ({T, b} : S).card ≤ largeDegree L u := by
          refine card_le_card fun x hx => ?_
          rcases (show x = T ∨ x = b by simpa using hx) with rfl | rfl
          · exact mem_filter.mpr ⟨hTL, by omega, huT⟩
          · exact mem_filter.mpr ⟨hbL, hb3, hub⟩
        rw [card_pair hbne.symm] at h2; omega
      have hTe_card : (T.erase u).card = 2 := by rw [card_erase_of_mem huT, hT3]
      obtain ⟨x1, x2, hx12, hTeq⟩ := card_eq_two.mp hTe_card
      have hx1T : x1 ∈ T := mem_of_mem_erase (by rw [hTeq]; simp)
      have hx2T : x2 ∈ T := mem_of_mem_erase (by rw [hTeq]; simp)
      let L0 := (large L).erase T
      let A1 := L0.filter fun b => x1 ∈ b
      let A2 := L0.filter fun b => x2 ∈ b
      have hA1L : A1 ⊆ L := fun b hb => (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb).1)).1
      have hA2L : A2 ⊆ L := fun b hb => (mem_filter.mp (mem_of_mem_erase (mem_filter.mp hb).1)).1
      have hdisjA : Disjoint A1 A2 := by
        refine disjoint_left.mpr fun b hb1 hb2 => ?_
        obtain ⟨hbL0, hx1b⟩ := mem_filter.mp hb1
        have hx2b := (mem_filter.mp hb2).2
        obtain ⟨hbne, hbL3⟩ := mem_erase.mp hbL0
        have hlin := QuadFrame.linear hL T hTL b (mem_filter.mp hbL3).1 hbne.symm
        have hsub : ({x1, x2} : B) ⊆ T ∩ b := by
          intro z hz; rcases (show z = x1 ∨ z = x2 by simpa using hz) with rfl | rfl
          · exact mem_inter.mpr ⟨hx1T, hx1b⟩
          · exact mem_inter.mpr ⟨hx2T, hx2b⟩
        have h2 := card_le_card hsub; rw [card_pair hx12] at h2; omega
      have hA1_le4 : A1.card ≤ 4 := by
        have h1 : A1.card + 1 ≤ largeDegree L x1 := by
          have hsub : insert T A1 ⊆ L.filter (fun b => 3 ≤ b.card ∧ x1 ∈ b) := by
            intro b hb; rcases mem_insert.mp hb with rfl | hb1
            · exact mem_filter.mpr ⟨hTL, by omega, hx1T⟩
            · obtain ⟨hbL0, hx1b⟩ := mem_filter.mp hb1
              obtain ⟨hbL, hb3⟩ := mem_filter.mp (mem_of_mem_erase hbL0)
              exact mem_filter.mpr ⟨hbL, hb3, hx1b⟩
          have hTn : T ∉ A1 := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
          have hc := card_le_card hsub; rw [card_insert_of_notMem hTn] at hc; exact hc
        have := largeDegree_le_five hL x1; omega
      have hA2_le4 : A2.card ≤ 4 := by
        have h1 : A2.card + 1 ≤ largeDegree L x2 := by
          have hsub : insert T A2 ⊆ L.filter (fun b => 3 ≤ b.card ∧ x2 ∈ b) := by
            intro b hb; rcases mem_insert.mp hb with rfl | hb2
            · exact mem_filter.mpr ⟨hTL, by omega, hx2T⟩
            · obtain ⟨hbL0, hx2b⟩ := mem_filter.mp hb2
              obtain ⟨hbL, hb3⟩ := mem_filter.mp (mem_of_mem_erase hbL0)
              exact mem_filter.mpr ⟨hbL, hb3, hx2b⟩
          have hTn : T ∉ A2 := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
          have hc := card_le_card hsub; rw [card_insert_of_notMem hTn] at hc; exact hc
        have := largeDegree_le_five hL x2; omega
      have hA1_no2 : ∀ b ∈ A1, x2 ∉ b := fun b hb h =>
        disjoint_left.mp hdisjA hb (mem_filter.mpr ⟨(mem_filter.mp hb).1, h⟩)
      have hA2_no1 : ∀ b ∈ A2, x1 ∉ b := fun b hb h =>
        disjoint_left.mp hdisjA (mem_filter.mpr ⟨(mem_filter.mp hb).1, h⟩) hb
      -- Every k ∈ K \ {T} meets T, hence lies in A1 ∪ A2!
      have hK_in_A : ∀ k ∈ K.erase T, k ∈ A1 ∨ k ∈ A2 := by
        intro k hk
        obtain ⟨hkne, hkK⟩ := mem_erase.mp hk
        have hkL0 : k ∈ L0 := mem_erase.mpr ⟨hkne, (mem_filter.mp hkK).1⟩
        obtain ⟨z, hz⟩ := hK_univ k hkK T hTL3 hkne.symm
        obtain ⟨hzk, hzT⟩ := mem_inter.mp hz
        have hzu : z ≠ u := fun h => hu_only k hkL0 (h ▸ hzk)
        have hz' : z ∈ T.erase u := mem_erase.mpr ⟨hzu, hzT⟩
        rw [hTeq] at hz'
        rcases (show z = x1 ∨ z = x2 by simpa using hz') with rfl | rfl
        · exact Or.inl (mem_filter.mpr ⟨hkL0, hzk⟩)
        · exact Or.inr (mem_filter.mpr ⟨hkL0, hzk⟩)
      -- First prove T ∉ K:
      have hTnK : T ∉ K := by
        intro hTK
        -- Then L0 ⊆ A1 ∪ A2, so A1.card + A2.card = 8 => A1.card = 4 and A2.card = 4!
        have hL0_sub : L0 ⊆ A1 ∪ A2 := by
          intro b hb
          obtain ⟨hbne, hbL3⟩ := mem_erase.mp hb
          obtain ⟨z, hz⟩ := hK_univ T hTK b hbL3 hbne
          obtain ⟨hzT, hzb⟩ := mem_inter.mp hz
          have hzu : z ≠ u := fun h => hu_only b hb (h ▸ hzb)
          have hz' : z ∈ T.erase u := mem_erase.mpr ⟨hzu, hzT⟩
          rw [hTeq] at hz'
          rcases (show z = x1 ∨ z = x2 by simpa using hz') with rfl | rfl
          · exact mem_union_left _ (mem_filter.mpr ⟨hb, hzb⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hb, hzb⟩)
        have h8 : 8 ≤ A1.card + A2.card := by
          rw [← card_union_of_disjoint hdisjA]
          have h := card_le_card hL0_sub; rw [card_erase_of_mem hTL3, hm9] at h; exact h
        have hA14 : A1.card = 4 := by omega
        have hA24 : A2.card = 4 := by omega
        -- Every block in A1 has card <= 4 -> card - 1 < 4 = A2.card -> misses some block of A2 -> NOT in K!
        -- Same for A2! So K.erase T = ∅, contradicting K.card >= 4!
        have hKe_empty : K.erase T = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro k hk
          rcases hK_in_A k hk with hk1 | hk2
          · have hk4 := QuadFrame.maxSize hL k (hA1L hk1)
            obtain ⟨b, hb, hno⟩ := exists_disjoint_of_card_gt hL hA2L
              (fun b hb => (mem_filter.mp hb).2) hA2_no1 (hA1L hk1) (mem_filter.mp hk1).2 (hA1_no2 k hk1) (by omega)
            exact hno (by
              rw [inter_comm]
              exact hK_univ k (mem_of_mem_erase hk) b (mem_of_mem_erase (mem_filter.mp hb).1)
                (fun he => disjoint_left.mp hdisjA hk1 (he ▸ hb)))
          · have hk4 := QuadFrame.maxSize hL k (hA2L hk2)
            obtain ⟨b, hb, hno⟩ := exists_disjoint_of_card_gt hL hA1L
              (fun b hb => (mem_filter.mp hb).2) hA1_no2 (hA2L hk2) (mem_filter.mp hk2).2 (hA2_no1 k hk2) (by omega)
            exact hno (by
              rw [inter_comm]
              exact hK_univ k (mem_of_mem_erase hk) b (mem_of_mem_erase (mem_filter.mp hb).1)
                (fun he => disjoint_left.mp hdisjA (he ▸ hb) hk2))
        have hkc := card_erase_of_mem hTK
        rw [hKe_empty, card_empty] at hkc; omega
      refine ⟨hTnK, ?_⟩
      -- Since T ∉ K, K ⊆ A1 ∪ A2, so |A1| + |A2| >= |K| >= 4.
      have hK_sub : K ⊆ A1 ∪ A2 := fun k hk =>
        (hK_in_A k (mem_erase.mpr ⟨fun h => hTnK (h ▸ hk), hk⟩)).elim (mem_union_left _) (mem_union_right _)
      -- If A1.card = 4: every k in A2 misses some block of A1, so K ∩ A2 = ∅ => K ⊆ A1!
      by_cases hA14 : A1.card = 4
      · refine ⟨x1, by rw [hTeq]; simp, fun k hk => ?_⟩
        rcases mem_union.mp (hK_sub hk) with hk1 | hk2
        · exact (mem_filter.mp hk1).2
        · exfalso
          have hk4 := QuadFrame.maxSize hL k (hA2L hk2)
          obtain ⟨b, hb, hno⟩ := exists_disjoint_of_card_gt hL hA1L
            (fun b hb => (mem_filter.mp hb).2) hA1_no2 (hA2L hk2) (mem_filter.mp hk2).2 (hA2_no1 k hk2) (by omega)
          exact hno (by
            rw [inter_comm]
            exact hK_univ k hk b (mem_of_mem_erase (mem_filter.mp hb).1)
              (fun he => disjoint_left.mp hdisjA (he ▸ hb) hk2))
      · by_cases hA24 : A2.card = 4
        · refine ⟨x2, by rw [hTeq]; simp, fun k hk => ?_⟩
          rcases mem_union.mp (hK_sub hk) with hk1 | hk2
          · exfalso
            have hk4 := QuadFrame.maxSize hL k (hA1L hk1)
            obtain ⟨b, hb, hno⟩ := exists_disjoint_of_card_gt hL hA2L
              (fun b hb => (mem_filter.mp hb).2) hA2_no1 (hA1L hk1) (mem_filter.mp hk1).2 (hA1_no2 k hk1) (by omega)
            exact hno (by
              rw [inter_comm]
              exact hK_univ k hk b (mem_of_mem_erase (mem_filter.mp hb).1)
                (fun he => disjoint_left.mp hdisjA hk1 (he ▸ hb)))
          · exact (mem_filter.mp hk2).2
        · -- Both A1.card <= 3 and A2.card <= 3; hmin6 gives A1.card + A2.card >= 6, so A1.card = 3 ∧ A2.card = 3!
          exfalso
          have hdegT : 6 ≤ A1.card + A2.card := by
            rw [← card_union_of_disjoint hdisjA]
            have hsub : (large L).filter (fun y => adj T y) ⊆ A1 ∪ A2 := by
              intro b hb
              obtain ⟨hbL3, hTb, z, hz⟩ := mem_filter.mp hb
              obtain ⟨hzT, hzb⟩ := mem_inter.mp hz
              have hbL0 : b ∈ L0 := mem_erase.mpr ⟨hTb.symm, hbL3⟩
              have hzu : z ≠ u := fun h => hu_only b hbL0 (h ▸ hzb)
              have hz' : z ∈ T.erase u := mem_erase.mpr ⟨hzu, hzT⟩
              rw [hTeq] at hz'
              rcases (show z = x1 ∨ z = x2 by simpa using hz') with rfl | rfl
              · exact mem_union_left _ (mem_filter.mpr ⟨hbL0, hzb⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨hbL0, hzb⟩)
            exact (hmin6 T hTL3).trans (card_le_card hsub)
          have hA13 : A1.card = 3 := by omega
          have hA23 : A2.card = 3 := by omega
          -- Every block in K must be a quad (any triple in A1 misses a block of A2, and vice versa)!
          have hK_quad : K ⊆ L.filter fun b => b.card = 4 := by
            intro k hk
            have hkL3 := (mem_filter.mp hk).1
            obtain ⟨hkL, hk3⟩ := mem_filter.mp hkL3
            have hk4 := QuadFrame.maxSize hL k hkL
            refine mem_filter.mpr ⟨hkL, ?_⟩
            by_contra hne4
            have hk_eq3 : k.card = 3 := by omega
            rcases mem_union.mp (hK_sub hk) with hk1 | hk2
            · obtain ⟨b, hb, hno⟩ := exists_disjoint_of_card_gt hL hA2L
                (fun b hb => (mem_filter.mp hb).2) hA2_no1 hkL (mem_filter.mp hk1).2 (hA1_no2 k hk1) (by omega)
              exact hno (by
                rw [inter_comm]
                exact hK_univ k hk b (mem_of_mem_erase (mem_filter.mp hb).1)
                  (fun he => disjoint_left.mp hdisjA hk1 (he ▸ hb)))
            · obtain ⟨b, hb, hno⟩ := exists_disjoint_of_card_gt hL hA1L
                (fun b hb => (mem_filter.mp hb).2) hA1_no2 hkL (mem_filter.mp hk2).2 (hA2_no1 k hk2) (by omega)
              exact hno (by
                rw [inter_comm]
                exact hK_univ k hk b (mem_of_mem_erase (mem_filter.mp hb).1)
                  (fun he => disjoint_left.mp hdisjA (he ▸ hb) hk2))
          have hle := card_le_card hK_quad
          omega
    obtain ⟨hTanK, xa, hxaT, hxaK⟩ := hT_conc a Ta hTaL hTa3 haT ha1
    obtain ⟨hTbnK, xb, hxbT, hxbK⟩ := hT_conc b Tb hTbL hTb3 hbT hb1
    obtain ⟨hTcnK, xc, hxcT, hxcK⟩ := hT_conc c_v Tc hTcL hTc3 hcT hc1
    -- Pick 2 distinct blocks k1, k2 ∈ K -> linearity forces xa = xb = xc!
    obtain ⟨k1, hk1, k2, hk2, hk12⟩ := one_lt_card.mp (by omega : 1 < K.card)
    have huniq_pt : ∀ x y : V, (∀ k ∈ K, x ∈ k) → (∀ k ∈ K, y ∈ k) → x = y := by
      intro x y hxK hyK
      by_contra hxy
      have hsub : ({x, y} : B) ⊆ k1 ∩ k2 := by
        intro z hz; rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
        · exact mem_inter.mpr ⟨hxK k1 hk1, hxK k2 hk2⟩
        · exact mem_inter.mpr ⟨hyK k1 hk1, hyK k2 hk2⟩
      have h2 := card_le_card hsub; rw [card_pair hxy] at h2
      have hlin := QuadFrame.linear hL k1 (mem_filter.mp (mem_filter.mp hk1).1).1
        k2 (mem_filter.mp (mem_filter.mp hk2).1).1 hk12
      omega
    have hxb_eq : xb = xa := huniq_pt xb xa hxbK hxaK
    have hxc_eq : xc = xa := huniq_pt xc xa hxcK hxaK
    -- Now xa lies in K ∪ {Ta, Tb, Tc} (size >= 7), contradicting largeDegree L xa <= 5!
    have h7 : (K ∪ {Ta, Tb, Tc}).card ≤ largeDegree L xa := by
      refine card_le_card fun x hx => ?_
      rcases mem_union.mp hx with hxK | hxT
      · obtain ⟨hxL, hx3⟩ := mem_filter.mp (mem_filter.mp hxK).1
        exact mem_filter.mpr ⟨hxL, hx3, hxaK x hxK⟩
      · rcases (show x = Ta ∨ x = Tb ∨ x = Tc by simpa using hxT) with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨(mem_filter.mp hTaL).1, by omega, mem_of_mem_erase hxaT⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp hTbL).1, by omega, mem_of_mem_erase (hxb_eq ▸ hxbT)⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp hTcL).1, by omega, mem_of_mem_erase (hxc_eq ▸ hxcT)⟩
    have hdisjKT : Disjoint K {Ta, Tb, Tc} := by
      refine disjoint_right.mpr fun x hxT hxK => ?_
      rcases (show x = Ta ∨ x = Tb ∨ x = Tc by simpa using hxT) with rfl | rfl | rfl
      · exact hTanK hxK
      · exact hTbnK hxK
      · exact hTcnK hxK
    have h3c : ({Ta, Tb, Tc} : S).card = 3 := by
      rw [card_insert_of_notMem (by simp [hTab, hTac]), card_pair hTbc]
    rw [card_union_of_disjoint hdisjKT, h3c] at h7
    have hle5 := largeDegree_le_five hL xa
    omega
  obtain ⟨col, hcol⟩ := col6_of_nine_no_K7_no_4univ (large L) hm9 adj hsym hirr hno7 (by convert hno4)
  apply hno6
  refine ⟨fun T => col T.1, ?_⟩
  intro T1 T2 hne hmeet
  have h1 : T1.1 ∈ large L := mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp T1.2).1, (mem_filter.mp T1.2).2⟩
  have h2 : T2.1 ∈ large L := mem_filter.mpr ⟨QuadCore.subset hM (mem_filter.mp T2.2).1, (mem_filter.mp T2.2).2⟩
  exact hcol T1.1 h1 T2.1 h2 ⟨fun h => hne (Subtype.ext h), hmeet⟩

-- ============================================================
-- Section 3: C_3 Helpers & Case 1 (|Fa| + |Fb| + |Fc| = 7)
-- ============================================================

private lemma unique_triple_of_pd9_td1 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {u : V} (hpd9 : pd M u = 9) (htd1 : td M u = 1) :
    ∃ T ∈ Triples M, u ∈ T ∧ T.card = 3 ∧ T ∈ large L ∧ largeDegree L u = 1 ∧
      (∀ w : V, w ∉ T → ({u, w} : B) ∈ Pairs M) ∧
      (∀ w : V, w ∈ T → ({u, w} : B) ∉ Pairs M) := by
  have hcard1 : ((Triples M).filter fun T => u ∈ T).card = 1 := htd1
  obtain ⟨T, hTeq⟩ := card_eq_one.mp hcard1
  have hTmem : T ∈ (Triples M).filter fun T => u ∈ T := hTeq ▸ mem_singleton_self T
  obtain ⟨hTM, huT⟩ := mem_filter.mp hTmem
  obtain ⟨hTinM, hTge3⟩ := mem_filter.mp hTM
  have hTinL : T ∈ L := QuadCore.subset hM hTinM
  have hTlarge : T ∈ large L := mem_filter.mpr ⟨hTinL, hTge3⟩
  have hld_le1 : largeDegree L u ≤ 1 := by
    have hvb := QuadCore.vertexBudget hM u
    rw [← pd_eq_pairDegree] at hvb; omega
  have hld_ge1 : 1 ≤ largeDegree L u := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTinL, hTge3, huT⟩⟩
  have hld1 : largeDegree L u = 1 := by omega
  have hqd0 : quadDegree L u = 0 := by
    have hvb := QuadCore.vertexBudget hM u
    rw [← pd_eq_pairDegree] at hvb; omega
  have hT3 : T.card = 3 := by
    have hTle4 := QuadFrame.maxSize hL T hTinL
    by_contra hne3
    have hT4 : T.card = 4 := by omega
    have hq1 : 1 ≤ quadDegree L u := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTinL, hT4, huT⟩⟩
    omega
  have hnoP : ∀ w : V, w ∈ T → ({u, w} : B) ∉ Pairs M := by
    intro w hwT hP
    have hne : u ≠ w := mem_pair_ne hP
    have hPM : ({u, w} : B) ∈ M := (mem_filter.mp hP).1
    have hlin := QuadFrame.linear hL ({u, w} : B) (QuadCore.subset hM hPM) T hTinL
      (fun he => by have := congrArg Finset.card he; rw [card_pair hne, hT3] at this; omega)
    have hsub : ({u, w} : B) ⊆ ({u, w} : B) ∩ T := by
      intro z hz; rcases (show z = u ∨ z = w by simpa using hz) with rfl | rfl
      · exact mem_inter.mpr ⟨by simp, huT⟩
      · exact mem_inter.mpr ⟨by simp, hwT⟩
    have h2 := card_le_card hsub; rw [card_pair hne] at h2; omega
  have hdisj : Disjoint T (nb (Pairs M) u) :=
    disjoint_left.mpr fun w hwT hwP => hnoP w hwT (mem_nb.mp hwP)
  have hnb9 : (nb (Pairs M) u).card = 9 := by
    rw [nb_card (fun e he => pair2 he)]; exact hpd9
  have huniv : T ∪ nb (Pairs M) u = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hdisj, hT3, hnb9]; decide
  refine ⟨T, hTM, huT, hT3, hTlarge, hld1, ?_, hnoP⟩
  intro w hwT
  have hm : w ∈ T ∪ nb (Pairs M) u := huniv ▸ mem_univ w
  exact mem_nb.mp ((mem_union.mp hm).resolve_left hwT)

private lemma nbA_card_eq_ac {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A) (u : V) :
    (univ.filter fun w : V => ∃ j : I, (({u, w} : B), j) ∈ A).card = ac A u := by
  refine card_bij (fun w hw =>
      let h := (mem_filter.mp hw).2
      (({u, w} : B), h.choose)) ?_ ?_ ?_
  · intro w hw
    have h := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨h.choose_spec, by simp⟩
  · intro w1 hw1 w2 hw2 heq
    have h1 := (mem_filter.mp hw1).2
    have h2 := (mem_filter.mp hw2).2
    have hp : ({u, w1} : B) = {u, w2} := congrArg Prod.fst heq
    have hw1_ne : u ≠ w1 := mem_pair_ne (hA.1 _ h1.choose_spec).1
    have hw1_in : w1 ∈ ({u, w2} : B) := hp ▸ by simp
    rcases (show w1 = u ∨ w1 = w2 by simpa using hw1_in) with h | h
    · exact absurd h.symm hw1_ne
    · exact h
  · intro p hp
    obtain ⟨hpA, hup⟩ := mem_filter.mp hp
    obtain ⟨w, hwu, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hup
    have hp' : (({u, w} : B), p.2) ∈ A := by
      have : p = ({u, w}, p.2) := Prod.ext hpe rfl
      rwa [← this]
    refine ⟨w, mem_filter.mpr ⟨mem_univ w, p.2, hp'⟩, ?_⟩
    have hex : ∃ j : I, (({u, w} : B), j) ∈ A := ⟨p.2, hp'⟩
    have hj := hex.choose_spec
    have hcol : hex.choose = p.2 := by
      by_contra hne
      have hne_p : (({u, w} : B), hex.choose) ≠ (({u, w} : B), p.2) := fun h => hne (congrArg Prod.snd h)
      exact (hA.2 _ hj _ hp' hne_p).1 rfl
    exact Prod.ext hpe.symm hcol

private lemma pair_mem_A_or_rem {M : S} {c : Paint M 7} {A : Assign} (_hA : Valid c A)
    {u w : V} (hP : ({u, w} : B) ∈ Pairs M) :
    ({u, w} : B) ∈ remaining M A ∨ ∃ j : I, (({u, w} : B), j) ∈ A := by
  by_cases h : ({u, w} : B) ∈ A.image Prod.fst
  · obtain ⟨p, hpA, hpe⟩ := mem_image.mp h
    exact Or.inr ⟨p.2, by rwa [← hpe]⟩
  · exact Or.inl (mem_sdiff.mpr ⟨hP, h⟩)

private lemma free_sub_used_of_rem {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {u w : V} (hrem : ({u, w} : B) ∈ remaining M A) :
    (univ : Finset I) \ used c A u ⊆ used c A w := by
  intro i hi
  have hna := no_add hA hmin hrem
  exact (mem_union.mp (hna ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2

private lemma trig_A_props {M : S} {c : Paint M 7} {A : Assign} (hA : Valid c A)
    (hmin : ∀ D, Valid c D → phi M A ≤ phi M D)
    {u v w : V} {j : I}
    (huv : ({u, v} : B) ∈ remaining M A) (hv5 : rdeg M A v = 5)
    (hp : (({u, w} : B), j) ∈ A) (hjv : j ∉ used c A v) :
    4 ≤ rdeg M A w ∧ (univ : Finset I) \ used c A u ⊆ used c A w := by
  have huv' : ({v, u} : B) ∈ remaining M A := by simpa [E19H4Absorb7Pd9.pair_comm] using huv
  have hge := (swap_rdeg_ge hA hmin huv' hp hjv).2
  have hu := recolor_used_univ hA hmin huv' hp hjv
  refine ⟨by omega, fun i hi => (mem_union.mp (hu ▸ mem_univ i)).resolve_left (mem_sdiff.mp hi).2⟩

private lemma ac_ge_two_of_rdeg5_used4 {L M : S} (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    {u : V} (hr5 : rdeg M A u = 5) (hu4 : (used c A u).card = 4) :
    2 ≤ ac A u ∧ 7 ≤ pd M u := by
  have hsp := residual_split hA u
  have huc := used_card hc hA u
  have hdb := d_bound hM u
  omega

-- Case 1: |Fa| = 2, |Fb| = 2, |Fc| = 3
set_option maxHeartbeats 600000 in
private lemma no_c3_case1 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    {c : Paint M 7} (hc : Proper c) {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D)
    (hr5 : ∀ v, rdeg M A v ≤ 5)
    {a b c_v : V} (hab : ({a, b} : B) ∈ remaining M A) (hac : ({a, c_v} : B) ∈ remaining M A)
    (hbc : ({b, c_v} : B) ∈ remaining M A)
    (ha5 : rdeg M A a = 5) (hb5 : rdeg M A b = 5) (hc5 : rdeg M A c_v = 5)
    (hFa2 : ((univ : Finset I) \ used c A a).card = 2)
    (hFb2 : ((univ : Finset I) \ used c A b).card = 2)
    (hFc3 : ((univ : Finset I) \ used c A c_v).card = 3) : False := by
  have hmin : ∀ D, Valid c D → phi M A ≤ phi M D := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  have hab_ne : a ≠ b := mem_pair_ne (mem_sdiff.mp hab).1
  have hac_ne : a ≠ c_v := mem_pair_ne (mem_sdiff.mp hac).1
  have hbc_ne : b ≠ c_v := mem_pair_ne (mem_sdiff.mp hbc).1
  let Fa := (univ : Finset I) \ used c A a
  let Fb := (univ : Finset I) \ used c A b
  let Fc := (univ : Finset I) \ used c A c_v
  have hd_ab : Disjoint Fa Fb := free_disj_of_rem hA hmin hab
  have hd_ac : Disjoint Fa Fc := free_disj_of_rem hA hmin hac
  have hd_bc : Disjoint Fb Fc := free_disj_of_rem hA hmin hbc
  have hF_univ : Fa ∪ Fb ∪ Fc = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_ac, hd_bc⟩),
        card_union_of_disjoint hd_ab]
    dsimp only [Fa, Fb, Fc]
    have : (univ : Finset I).card = 7 := by decide
    omega
  have hua5 : (used c A a).card = 5 := by
    have := card_sdiff_of_subset (subset_univ (used c A a))
    have : (univ : Finset I).card = 7 := by decide
    omega
  have hub5 : (used c A b).card = 5 := by
    have := card_sdiff_of_subset (subset_univ (used c A b))
    have : (univ : Finset I).card = 7 := by decide
    omega
  have huc4 : (used c A c_v).card = 4 := by
    have := card_sdiff_of_subset (subset_univ (used c A c_v))
    have : (univ : Finset I).card = 7 := by decide
    omega
  have hpda9 : pd M a = 9 := by
    have h2 := pd_le_nine hM a
    by_contra hne
    have h1 := rdeg_add_used_le_of_pd hM hc hA (by omega : pd M a ≤ 8) ⟨by omega, by omega⟩
    omega
  have hpdb9 : pd M b = 9 := by
    have h2 := pd_le_nine hM b
    by_contra hne
    have h1 := rdeg_add_used_le_of_pd hM hc hA (by omega : pd M b ≤ 8) ⟨by omega, by omega⟩
    omega
  have htda1 : td M a = 1 := by
    have := residual_split hA a; have := used_card hc hA a; omega
  have htdb1 : td M b = 1 := by
    have := residual_split hA b; have := used_card hc hA b; omega
  obtain ⟨hacc2, hpdc7⟩ := ac_ge_two_of_rdeg5_used4 hM hc hA hc5 huc4
  obtain ⟨Ta, _, haTa, hTa3, _, _, hTa_out, _⟩ := unique_triple_of_pd9_td1 hL hM hpda9 htda1
  obtain ⟨Tb, _, hbTb, hTb3, _, _, hTb_out, _⟩ := unique_triple_of_pd9_td1 hL hM hpdb9 htdb1
  -- Every A-edge of a, b, c_v is triggered!
  have htrig_a : ∀ w j, (({a, w} : B), j) ∈ A → 4 ≤ rdeg M A w ∧ Fa ⊆ used c A w := by
    intro w j hp
    have hj : j ∈ used c A a := mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩)
    have hjnFa : j ∉ Fa := fun h => (mem_sdiff.mp h).2 hj
    have hj_in : j ∈ Fb ∪ Fc := by
      have hm : j ∈ Fa ∪ Fb ∪ Fc := hF_univ ▸ mem_univ j
      rcases mem_union.mp hm with h1 | h2
      · exact mem_union_left _ ((mem_union.mp h1).resolve_left hjnFa)
      · exact mem_union_right _ h2
    rcases mem_union.mp hj_in with hjFb | hjFc
    · exact trig_A_props hA hmin hab hb5 hp (mem_sdiff.mp hjFb).2
    · exact trig_A_props hA hmin hac hc5 hp (mem_sdiff.mp hjFc).2
  have htrig_b : ∀ w j, (({b, w} : B), j) ∈ A → 4 ≤ rdeg M A w ∧ Fb ⊆ used c A w := by
    intro w j hp
    have hj : j ∈ used c A b := mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩)
    have hjnFb : j ∉ Fb := fun h => (mem_sdiff.mp h).2 hj
    have hj_in : j ∈ Fa ∪ Fc := by
      have hm : j ∈ Fa ∪ Fb ∪ Fc := hF_univ ▸ mem_univ j
      rcases mem_union.mp hm with h1 | h2
      · exact mem_union_left _ ((mem_union.mp h1).resolve_right hjnFb)
      · exact mem_union_right _ h2
    rcases mem_union.mp hj_in with hjFa | hjFc
    · exact trig_A_props hA hmin (by simpa [E19H4Absorb7Pd9.pair_comm] using hab) ha5 hp (mem_sdiff.mp hjFa).2
    · exact trig_A_props hA hmin hbc hc5 hp (mem_sdiff.mp hjFc).2
  have htrig_c : ∀ w j, (({c_v, w} : B), j) ∈ A → 4 ≤ rdeg M A w ∧ Fc ⊆ used c A w := by
    intro w j hp
    have hj : j ∈ used c A c_v := mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩)
    have hjnFc : j ∉ Fc := fun h => (mem_sdiff.mp h).2 hj
    have hj_in : j ∈ Fa ∪ Fb := by
      have hm : j ∈ Fa ∪ Fb ∪ Fc := hF_univ ▸ mem_univ j
      exact (mem_union.mp hm).resolve_right hjnFc
    rcases mem_union.mp hj_in with hjFa | hjFb
    · exact trig_A_props hA hmin (by simpa [E19H4Absorb7Pd9.pair_comm] using hac) ha5 hp (mem_sdiff.mp hjFa).2
    · exact trig_A_props hA hmin (by simpa [E19H4Absorb7Pd9.pair_comm] using hbc) hb5 hp (mem_sdiff.mp hjFb).2
  have hFa_pairs : ∀ w ∈ nb (Pairs M) a, Fa ⊆ used c A w := fun w hw =>
    (pair_mem_A_or_rem hA (mem_nb.mp hw)).elim (free_sub_used_of_rem hA hmin) fun ⟨j, hp⟩ => (htrig_a w j hp).2
  have hFb_pairs : ∀ w ∈ nb (Pairs M) b, Fb ⊆ used c A w := fun w hw =>
    (pair_mem_A_or_rem hA (mem_nb.mp hw)).elim (free_sub_used_of_rem hA hmin) fun ⟨j, hp⟩ => (htrig_b w j hp).2
  have hFc_pairs : ∀ w ∈ nb (Pairs M) c_v, Fc ⊆ used c A w := fun w hw =>
    (pair_mem_A_or_rem hA (mem_nb.mp hw)).elim (free_sub_used_of_rem hA hmin) fun ⟨j, hp⟩ => (htrig_c w j hp).2
  -- Lower bound: sum_w |used w| >= 57
  have hsum_used : 57 ≤ ∑ w : V, (used c A w).card := by
    have hcnt : ∀ (F : Finset I) (S0 : B), (∀ w ∈ S0, F ⊆ used c A w) →
        S0.card * F.card ≤ ∑ w : V, (used c A w ∩ F).card := by
      intro F S0 hsub
      calc S0.card * F.card = ∑ _w ∈ S0, F.card := by rw [sum_const, smul_eq_mul]
        _ = ∑ w ∈ S0, (used c A w ∩ F).card :=
            sum_congr rfl fun w hw => by rw [inter_eq_right.mpr (hsub w hw)]
        _ ≤ ∑ w : V, (used c A w ∩ F).card := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have h1 := hcnt Fa (nb (Pairs M) a) hFa_pairs
    have h2 := hcnt Fb (nb (Pairs M) b) hFb_pairs
    have h3 := hcnt Fc (nb (Pairs M) c_v) hFc_pairs
    have hpa : (nb (Pairs M) a).card = 9 := by rw [nb_card (fun e he => pair2 he)]; exact hpda9
    have hpb : (nb (Pairs M) b).card = 9 := by rw [nb_card (fun e he => pair2 he)]; exact hpdb9
    have hpc : 7 ≤ (nb (Pairs M) c_v).card := by rw [nb_card (fun e he => pair2 he)]; exact hpdc7
    have hsplit : ∀ w : V, (used c A w).card =
        (used c A w ∩ Fa).card + (used c A w ∩ Fb).card + (used c A w ∩ Fc).card := by
      intro w
      have h12 : Disjoint (used c A w ∩ Fa) (used c A w ∩ Fb) :=
        disjoint_left.mpr fun i hi1 hi2 => disjoint_left.mp hd_ab (mem_inter.mp hi1).2 (mem_inter.mp hi2).2
      have h123 : Disjoint ((used c A w ∩ Fa) ∪ (used c A w ∩ Fb)) (used c A w ∩ Fc) :=
        disjoint_left.mpr fun i hi1 hi2 => by
          rcases mem_union.mp hi1 with h | h
          · exact disjoint_left.mp hd_ac (mem_inter.mp h).2 (mem_inter.mp hi2).2
          · exact disjoint_left.mp hd_bc (mem_inter.mp h).2 (mem_inter.mp hi2).2
      rw [← card_union_of_disjoint h12, ← card_union_of_disjoint h123]
      congr 1; ext i
      simp only [mem_union, mem_inter]
      constructor
      · intro hi
        have hm : i ∈ Fa ∪ Fb ∪ Fc := hF_univ ▸ mem_univ i
        rcases mem_union.mp hm with h1 | h2
        · rcases mem_union.mp h1 with ha | hb
          · exact Or.inl (Or.inl ⟨hi, ha⟩)
          · exact Or.inl (Or.inr ⟨hi, hb⟩)
        · exact Or.inr ⟨hi, h2⟩
      · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    have htot : ∑ w : V, (used c A w).card =
        (∑ w : V, (used c A w ∩ Fa).card) + (∑ w : V, (used c A w ∩ Fb).card) +
        (∑ w : V, (used c A w ∩ Fc).card) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun w _ => hsplit w
    have hFa2' : Fa.card = 2 := hFa2
    have hFb2' : Fb.card = 2 := hFb2
    have hFc3' : Fc.card = 3 := hFc3
    rw [hpa, hFa2'] at h1; rw [hpb, hFb2'] at h2; rw [hFc3'] at h3
    omega
  -- Find v ∈ (nb E c_v \ {a, b}) \ (Ta ∪ Tb)!
  let nbAc := univ.filter fun w : V => ∃ j : I, (({c_v, w} : B), j) ∈ A
  let Yc := (nb (remaining M A) c_v) \ {a, b}
  let Uab := (Ta.erase a) ∪ (Tb.erase b)
  have hUab_le4 : Uab.card ≤ 4 := by
    have h := card_union_le (Ta.erase a) (Tb.erase b)
    rw [card_erase_of_mem haTa, card_erase_of_mem hbTb, hTa3, hTb3] at h; omega
  have hnbAc_sub : nbAc ⊆ Uab := by
    intro w hw
    obtain ⟨j, hp⟩ := (mem_filter.mp hw).2
    have ⟨hr4, hFc_w⟩ := htrig_c w j hp
    by_contra hnU
    have hwa : w ∉ Ta := by
      intro hwT
      by_cases hweq : w = a
      · rw [hweq] at hp
        exact (mem_sdiff.mp hac).2 (mem_image.mpr ⟨_, hp, E19H4Absorb7Pd9.pair_comm c_v a⟩)
      · exact hnU (mem_union_left _ (mem_erase.mpr ⟨hweq, hwT⟩))
    have hwb : w ∉ Tb := by
      intro hwT
      by_cases hweq : w = b
      · rw [hweq] at hp
        exact (mem_sdiff.mp hbc).2 (mem_image.mpr ⟨_, hp, E19H4Absorb7Pd9.pair_comm c_v b⟩)
      · exact hnU (mem_union_right _ (mem_erase.mpr ⟨hweq, hwT⟩))
    have hFa_w := hFa_pairs w (mem_nb.mpr (hTa_out w hwa))
    have hFb_w := hFb_pairs w (mem_nb.mpr (hTb_out w hwb))
    have hu7 : (used c A w).card = 7 := by
      apply le_antisymm
      · exact (card_le_card (subset_univ _)).trans_eq (by decide)
      · have hsub : Fa ∪ Fb ∪ Fc ⊆ used c A w := union_subset (union_subset hFa_w hFb_w) hFc_w
        rw [hF_univ] at hsub
        exact (by decide : 7 ≤ (univ : Finset I).card).trans (card_le_card hsub)
    have h10 := rdeg_add_used_le_ten hM hc hA w
    omega
  have hdisj_c : Disjoint nbAc Yc := by
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    obtain ⟨j, hp⟩ := (mem_filter.mp hw1).2
    have hrem := mem_nb.mp (mem_sdiff.mp hw2).1
    exact (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hp, rfl⟩)
  have hYc_card : Yc.card = 3 := by
    have hsub : ({a, b} : B) ⊆ nb (remaining M A) c_v := by
      intro x hx; rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
      · exact mem_nb.mpr (by simpa [E19H4Absorb7Pd9.pair_comm] using hac)
      · exact mem_nb.mpr (by simpa [E19H4Absorb7Pd9.pair_comm] using hbc)
    dsimp only [Yc]
    rw [card_sdiff_of_subset hsub, nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1), card_pair hab_ne]
    change rdeg M A c_v - 2 = 3; omega
  have hnbAc_ge2 : 2 ≤ nbAc.card := by rw [nbA_card_eq_ac hA]; exact hacc2
  have hv_ex : (Yc \ Uab).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hne
    have hsub : nbAc ∪ Yc ⊆ Uab := union_subset hnbAc_sub hne
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj_c] at hle; omega
  obtain ⟨v, hv⟩ := hv_ex
  obtain ⟨hvYc, hvnU⟩ := mem_sdiff.mp hv
  obtain ⟨hvEc, hvn_ab⟩ := mem_sdiff.mp hvYc
  have hva_ne : v ≠ a := fun h => hvn_ab (by simp [h])
  have hvb_ne : v ≠ b := fun h => hvn_ab (by simp [h])
  have hvc_ne : v ≠ c_v := mem_pair_ne (mem_sdiff.mp (mem_nb.mp hvEc)).1 |>.symm
  have hvnTa : v ∉ Ta := fun h => hvnU (mem_union_left _ (mem_erase.mpr ⟨hva_ne, h⟩))
  have hvnTb : v ∉ Tb := fun h => hvnU (mem_union_right _ (mem_erase.mpr ⟨hvb_ne, h⟩))
  have hvPa : ({a, v} : B) ∈ Pairs M := hTa_out v hvnTa
  have hvPb : ({b, v} : B) ∈ Pairs M := hTb_out v hvnTb
  have huv7 : (used c A v).card = 7 := by
    have hFa_v := hFa_pairs v (mem_nb.mpr hvPa)
    have hFb_v := hFb_pairs v (mem_nb.mpr hvPb)
    have hFc_v := free_sub_used_of_rem hA hmin (mem_nb.mp hvEc)
    have hsub : Fa ∪ Fb ∪ Fc ⊆ used c A v := union_subset (union_subset hFa_v hFb_v) hFc_v
    rw [hF_univ] at hsub
    exact le_antisymm ((card_le_card (subset_univ _)).trans_eq (by decide))
      ((by decide : 7 ≤ (univ : Finset I).card).trans (card_le_card hsub))
  have hrv_le3 : rdeg M A v ≤ 3 := by
    have := rdeg_add_used_le_ten hM hc hA v; omega
  have hvEa : ({a, v} : B) ∈ remaining M A :=
    (pair_mem_A_or_rem hA hvPa).resolve_right fun ⟨j, hp⟩ => by
      have := (htrig_a v j hp).1; omega
  have hvEb : ({b, v} : B) ∈ remaining M A :=
    (pair_mem_A_or_rem hA hvPb).resolve_right fun ⟨j, hp⟩ => by
      have := (htrig_b v j hp).1; omega
  have hvEc' : ({c_v, v} : B) ∈ remaining M A := mem_nb.mp hvEc
  have hrv3 : rdeg M A v = 3 := by
    have h3 : ({a, b, c_v} : B).card ≤ (nb (remaining M A) v).card := by
      refine card_le_card fun x hx => ?_
      rcases (show x = a ∨ x = b ∨ x = c_v by simpa using hx) with rfl | rfl | rfl
      · exact mem_nb.mpr (by simpa [E19H4Absorb7Pd9.pair_comm] using hvEa)
      · exact mem_nb.mpr (by simpa [E19H4Absorb7Pd9.pair_comm] using hvEb)
      · exact mem_nb.mpr (by simpa [E19H4Absorb7Pd9.pair_comm] using hvEc')
    rw [card_insert_of_notMem (by simp [hab_ne, hac_ne]), card_pair hbc_ne,
        nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1)] at h3
    change 3 ≤ rdeg M A v at h3; omega
  have hacv6 : 6 ≤ ac A v := by
    have h1 := used_card hc hA v
    have h2 := d_bound hM v
    have h3 := residual_split hA v
    omega
  -- All z ∈ nbAv have rdeg >= 4, and nbAv is disjoint from {a, b, c_v, v}!
  let nbAv := univ.filter fun z : V => ∃ j : I, (({v, z} : B), j) ∈ A
  have hnbAv_ge6 : 6 ≤ nbAv.card := by rw [nbA_card_eq_ac hA]; exact hacv6
  have hnbAv_disj : Disjoint nbAv {a, b, c_v, v} := by
    refine disjoint_left.mpr fun z hz1 hz2 => ?_
    obtain ⟨j, hp⟩ := (mem_filter.mp hz1).2
    rcases (show z = a ∨ z = b ∨ z = c_v ∨ z = v by simpa using hz2) with hz_eq | hz_eq | hz_eq | hz_eq
    · rw [hz_eq] at hp; exact (mem_sdiff.mp hvEa).2 (mem_image.mpr ⟨_, hp, E19H4Absorb7Pd9.pair_comm v a⟩)
    · rw [hz_eq] at hp; exact (mem_sdiff.mp hvEb).2 (mem_image.mpr ⟨_, hp, E19H4Absorb7Pd9.pair_comm v b⟩)
    · rw [hz_eq] at hp; exact (mem_sdiff.mp hvEc').2 (mem_image.mpr ⟨_, hp, E19H4Absorb7Pd9.pair_comm v c_v⟩)
    · rw [hz_eq] at hp; exact mem_pair_ne (hA.1 _ hp).1 rfl
  have hnbAv_rd4 : ∀ z ∈ nbAv, 4 ≤ rdeg M A z := by
    intro z hz
    obtain ⟨j, hp⟩ := (mem_filter.mp hz).2
    have hm : j ∈ Fa ∪ Fb ∪ Fc := hF_univ ▸ mem_univ j
    rcases mem_union.mp hm with h1 | hjFc
    · rcases mem_union.mp h1 with hjFa | hjFb
      · exact (trig_A_props hA hmin (by simpa [E19H4Absorb7Pd9.pair_comm] using hvEa) ha5 hp (mem_sdiff.mp hjFa).2).1
      · exact (trig_A_props hA hmin (by simpa [E19H4Absorb7Pd9.pair_comm] using hvEb) hb5 hp (mem_sdiff.mp hjFb).2).1
    · exact (trig_A_props hA hmin (by simpa [E19H4Absorb7Pd9.pair_comm] using hvEc') hc5 hp (mem_sdiff.mp hjFc).2).1
  have h4card : ({a, b, c_v, v} : B).card = 4 := by
    rw [card_insert_of_notMem (by simp [hab_ne, hac_ne, hva_ne.symm]),
        card_insert_of_notMem (by simp [hbc_ne, hvb_ne.symm]),
        card_pair hvc_ne.symm]
  have hsum_4 : ∑ x ∈ ({a, b, c_v, v} : B), rdeg M A x = 18 := by
    rw [sum_insert (by simp [hab_ne, hac_ne, hva_ne.symm]),
        sum_insert (by simp [hbc_ne, hvb_ne.symm]),
        sum_insert (by simp [hvc_ne.symm]), sum_singleton, ha5, hb5, hc5, hrv3]
    rfl
  have hsum_nbAv : 4 * nbAv.card ≤ ∑ z ∈ nbAv, rdeg M A z := by
    calc 4 * nbAv.card = ∑ _z ∈ nbAv, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ nbAv, rdeg M A z := sum_le_sum hnbAv_rd4
  have hsum_rd_split : ∑ x : V, rdeg M A x =
      (∑ x ∈ ({a, b, c_v, v} : B), rdeg M A x) + (∑ z ∈ nbAv, rdeg M A z) +
      (∑ x ∈ (univ : B) \ (nbAv ∪ {a, b, c_v, v}), rdeg M A x) := by
    have hun : (nbAv ∪ {a, b, c_v, v}) ∪ ((univ : B) \ (nbAv ∪ {a, b, c_v, v})) = univ :=
      union_sdiff_of_subset (subset_univ _)
    conv_lhs => rw [← hun]
    rw [sum_union disjoint_sdiff, sum_union hnbAv_disj]
    omega
  have hsum_rd_ge42 : 42 ≤ ∑ x : V, rdeg M A x := by omega
  -- Global budget forces m_L = 9, q_L = 1, and exact equality sum_rd = 42!
  have hbud := sum_rdeg_add_used_le_132 hL hM hc hA
  have hm9_ge := QuadFrame.enoughLarge hL
  have hq1_ge := one_le_quad_card hL
  have hm9 : (large L).card = 9 := by omega
  have hq1 : (L.filter fun x => x.card = 4).card = 1 := by omega
  have htd_le28 : ∑ x : V, td M x ≤ 28 := by
    calc ∑ x : V, td M x ≤ ∑ x : V, largeDegree L x := sum_le_sum fun x _ => td_le_largeDegree hM x
      _ = 3 * (large L).card + (L.filter fun x => x.card = 4).card := sum_largeDegree_eq hL
      _ = 28 := by omega
  have hac_ge29 : 29 ≤ ∑ x : V, ac A x := by
    have hused : ∑ x : V, (used c A x).card = (∑ x : V, td M x) + (∑ x : V, ac A x) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => used_card hc hA x
    omega
  have hac_ge30 : 30 ≤ ∑ x : V, ac A x := by
    have hev := sum_ac_eq_two_mul hA; omega
  have hpd_le72 : ∑ x : V, pd M x ≤ 72 := by
    have := sum_pd_add_6m_6q_le_132 hL hM; omega
  have hpd_eq : ∑ x : V, pd M x = (∑ x : V, rdeg M A x) + (∑ x : V, ac A x) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => (residual_split hA x).symm
  have hsum_rd42 : ∑ x : V, rdeg M A x = 42 := by omega
  -- Exact equality forces nbAv.card = 6, rdeg = 4 on nbAv, rdeg = 0 outside => S5 = {a, b, c_v}!
  have hnbAv6 : nbAv.card = 6 := by omega
  have hsum_nbAv24 : ∑ z ∈ nbAv, rdeg M A z = 24 := by omega
  have hsum_rest0 : ∑ x ∈ (univ : B) \ (nbAv ∪ {a, b, c_v, v}), rdeg M A x = 0 := by omega
  have hnbAv_eq4 : ∀ z ∈ nbAv, rdeg M A z = 4 := by
    intro z hz
    by_contra hne
    have hge5 : 5 ≤ rdeg M A z := by have := hnbAv_rd4 z hz; omega
    have hlt : ∑ x ∈ nbAv, 4 < ∑ x ∈ nbAv, rdeg M A x := sum_lt_sum hnbAv_rd4 ⟨z, hz, by omega⟩
    rw [sum_const, smul_eq_mul, hnbAv6] at hlt; omega
  have hS5_eq : S5 M A = {a, b, c_v} := by
    ext x
    simp only [S5, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hx5
      by_contra hnot
      have hxa : x ≠ a := fun h => hnot (Or.inl h)
      have hxb : x ≠ b := fun h => hnot (Or.inr (Or.inl h))
      have hxc : x ≠ c_v := fun h => hnot (Or.inr (Or.inr h))
      by_cases hxv : x = v
      · subst hxv; omega
      · by_cases hxA : x ∈ nbAv
        · have := hnbAv_eq4 x hxA; omega
        · have hxR : x ∈ (univ : B) \ (nbAv ∪ {a, b, c_v, v}) :=
            mem_sdiff.mpr ⟨mem_univ x, by simp [hxA, hxa, hxb, hxc, hxv]⟩
          have h0 : rdeg M A x = 0 :=
            (sum_eq_zero_iff.mp hsum_rest0) x hxR
          omega
    · rintro (rfl | rfl | rfl) <;> assumption
  -- Apply phi2_swap_54 to EVERY z ∈ nbAv: each z has >= 2 E-neighbors in {a, b, c_v}!
  have hdeg5_u : ∀ u ∈ ({a, b, c_v} : B), (nb (remaining M A) u ∩ S5 M A).card = 2 := by
    intro u hu
    rw [hS5_eq]
    rcases (show u = a ∨ u = b ∨ u = c_v by simpa using hu) with hu_eq | hu_eq | hu_eq
    · rw [hu_eq]
      have heq : nb (remaining M A) a ∩ {a, b, c_v} = {b, c_v} := by
        ext x; simp only [mem_inter, mem_nb, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl | rfl⟩
          · exact absurd rfl (mem_pair_ne (mem_sdiff.mp hx).1)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hab, Or.inr (Or.inl rfl)⟩
          · exact ⟨hac, Or.inr (Or.inr rfl)⟩
      rw [heq, card_pair hbc_ne]
    · rw [hu_eq]
      have heq : nb (remaining M A) b ∩ {a, b, c_v} = {a, c_v} := by
        ext x; simp only [mem_inter, mem_nb, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact absurd rfl (mem_pair_ne (mem_sdiff.mp hx).1)
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨by simpa [E19H4Absorb7Pd9.pair_comm] using hab, Or.inl rfl⟩
          · exact ⟨hbc, Or.inr (Or.inr rfl)⟩
      rw [heq, card_pair hac_ne]
    · rw [hu_eq]
      have heq : nb (remaining M A) c_v ∩ {a, b, c_v} = {a, b} := by
        ext x; simp only [mem_inter, mem_nb, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl (mem_pair_ne (mem_sdiff.mp hx).1)
        · rintro (rfl | rfl)
          · exact ⟨by simpa [E19H4Absorb7Pd9.pair_comm] using hac, Or.inl rfl⟩
          · exact ⟨by simpa [E19H4Absorb7Pd9.pair_comm] using hbc, Or.inr (Or.inl rfl)⟩
      rw [heq, card_pair hab_ne]
  have hz_ge2 : ∀ z ∈ nbAv, 2 ≤ (nb (remaining M A) z ∩ {a, b, c_v}).card := by
    intro z hz
    obtain ⟨j, hp⟩ := (mem_filter.mp hz).2
    have hrz4 : rdeg M A z = 4 := hnbAv_eq4 z hz
    have hstep : ∀ u : V, u ∈ ({a, b, c_v} : B) → ({v, u} : B) ∈ remaining M A →
        rdeg M A u = 5 → j ∉ used c A u → 2 ≤ (nb (remaining M A) z ∩ {a, b, c_v}).card := by
      intro u hu hvu hru hju
      have hsw := phi2_swap_54 hA hmin2 hr5 hp hvu hju hru (by omega)
      have he5le := e5_le_of_phi2_le (hmin2 _ hsw.2.1) hsw.2.2.1.symm
      have heq5 := hsw.2.2.2.2
      have hrv_ne5 : rdeg M A v ≠ 5 := by omega
      simp only [hrv_ne5, ↓reduceIte, add_zero] at heq5
      have hd2 := hdeg5_u u hu
      have hle : ((nb (remaining M A) z ∩ S5 M A).erase u).card ≤ (nb (remaining M A) z ∩ {a, b, c_v}).card := by
        rw [hS5_eq]; exact card_le_card (erase_subset _ _)
      omega
    have hm : j ∈ Fa ∪ Fb ∪ Fc := hF_univ ▸ mem_univ j
    rcases mem_union.mp hm with h1 | hjFc
    · rcases mem_union.mp h1 with hjFa | hjFb
      · exact hstep a (by simp) (by simpa [E19H4Absorb7Pd9.pair_comm] using hvEa) ha5 (mem_sdiff.mp hjFa).2
      · exact hstep b (by simp) (by simpa [E19H4Absorb7Pd9.pair_comm] using hvEb) hb5 (mem_sdiff.mp hjFb).2
    · exact hstep c_v (by simp) (by simpa [E19H4Absorb7Pd9.pair_comm] using hvEc') hc5 (mem_sdiff.mp hjFc).2
  -- Double count E-edges between nbAv and {a, b, c_v}: >= 12 vs <= 6!
  have h12 : 12 ≤ ∑ z ∈ nbAv, (nb (remaining M A) z ∩ {a, b, c_v}).card := by
    calc 12 = ∑ _z ∈ nbAv, 2 := by rw [sum_const, smul_eq_mul, hnbAv6]
      _ ≤ ∑ z ∈ nbAv, (nb (remaining M A) z ∩ {a, b, c_v}).card := sum_le_sum hz_ge2
  have hswap_cnt : ∑ z ∈ nbAv, (nb (remaining M A) z ∩ {a, b, c_v}).card =
      ∑ u ∈ ({a, b, c_v} : B), (nb (remaining M A) u ∩ nbAv).card := by
    calc ∑ z ∈ nbAv, (nb (remaining M A) z ∩ {a, b, c_v}).card
        = ∑ z ∈ nbAv, ∑ u ∈ ({a, b, c_v} : B), if ({z, u} : B) ∈ remaining M A then 1 else 0 := by
          refine sum_congr rfl fun z _ => ?_
          rw [← sum_filter, card_eq_sum_ones]; congr 1; ext u; simp [mem_nb, and_comm]
      _ = ∑ u ∈ ({a, b, c_v} : B), ∑ z ∈ nbAv, if ({z, u} : B) ∈ remaining M A then 1 else 0 := sum_comm
      _ = ∑ u ∈ ({a, b, c_v} : B), (nb (remaining M A) u ∩ nbAv).card := by
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_filter, card_eq_sum_ones]; congr 1; ext z; simp [mem_nb, E19H4Absorb7Pd9.pair_comm, and_comm]
  have hu_le2 : ∀ u ∈ ({a, b, c_v} : B), (nb (remaining M A) u ∩ nbAv).card ≤ 2 := by
    intro u hu
    -- u has 3 E-neighbors inside {a, b, c_v, v} (disjoint from nbAv), and rdeg u = 5!
    have hdisj_u : Disjoint (nb (remaining M A) u ∩ nbAv) (nb (remaining M A) u ∩ {a, b, c_v, v}) :=
      disjoint_left.mpr fun x hx1 hx2 => disjoint_left.mp hnbAv_disj (mem_inter.mp hx1).2 (mem_inter.mp hx2).2
    have hsub_u : (nb (remaining M A) u ∩ nbAv) ∪ (nb (remaining M A) u ∩ {a, b, c_v, v}) ⊆ nb (remaining M A) u :=
      union_subset inter_subset_left inter_subset_left
    have hle5 := card_le_card hsub_u
    rw [card_union_of_disjoint hdisj_u, nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1)] at hle5
    have hru5 : PairDegree (remaining M A) u = 5 := by
      rcases (show u = a ∨ u = b ∨ u = c_v by simpa using hu) with rfl | rfl | rfl <;> assumption
    have h3 : 3 ≤ (nb (remaining M A) u ∩ {a, b, c_v, v}).card := by
      have hv_in : v ∈ nb (remaining M A) u ∩ {a, b, c_v, v} := by
        refine mem_inter.mpr ⟨mem_nb.mpr ?_, by simp⟩
        rcases (show u = a ∨ u = b ∨ u = c_v by simpa using hu) with rfl | rfl | rfl
        · exact hvEa
        · exact hvEb
        · exact hvEc'
      have hvn3 : v ∉ nb (remaining M A) u ∩ {a, b, c_v} := fun h =>
        by simp [hva_ne, hvb_ne, hvc_ne] at h
      have hsub3 : insert v (nb (remaining M A) u ∩ {a, b, c_v}) ⊆ nb (remaining M A) u ∩ {a, b, c_v, v} := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact hv_in
        · exact mem_inter.mpr ⟨(mem_inter.mp hx').1, by
            have hm := (mem_inter.mp hx').2
            rcases (show x = a ∨ x = b ∨ x = c_v by simpa using hm) with rfl | rfl | rfl <;> simp⟩
      have hc := card_le_card hsub3
      rw [card_insert_of_notMem hvn3] at hc
      have hd2 := hdeg5_u u hu
      rw [hS5_eq] at hd2; omega
    omega
  have hle6 : ∑ u ∈ ({a, b, c_v} : B), (nb (remaining M A) u ∩ nbAv).card ≤ 6 := by
    calc _ ≤ ∑ _u ∈ ({a, b, c_v} : B), 2 := sum_le_sum hu_le2
      _ = 6 := by rw [sum_const, smul_eq_mul, card_insert_of_notMem (by simp [hab_ne, hac_ne]), card_pair hbc_ne]
  omega

-- ============================================================
-- Section 4: C_3 Case 2 (|Fa| = |Fb| = |Fc| = 2)
-- ============================================================

set_option maxHeartbeats 800000 in
private lemma no_c3_case2 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D)
    (hr5 : ∀ v, rdeg M A v ≤ 5)
    {a b c_v : V} (hab : ({a, b} : B) ∈ remaining M A) (hac : ({a, c_v} : B) ∈ remaining M A)
    (hbc : ({b, c_v} : B) ∈ remaining M A)
    (ha5 : rdeg M A a = 5) (hb5 : rdeg M A b = 5) (hc5 : rdeg M A c_v = 5)
    (hFa2 : ((univ : Finset I) \ used c A a).card = 2)
    (hFb2 : ((univ : Finset I) \ used c A b).card = 2)
    (hFc2 : ((univ : Finset I) \ used c A c_v).card = 2) : False := by
  have hmin : ∀ D, Valid c D → phi M A ≤ phi M D := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  have hab_ne : a ≠ b := mem_pair_ne (mem_sdiff.mp hab).1
  have hac_ne : a ≠ c_v := mem_pair_ne (mem_sdiff.mp hac).1
  have hbc_ne : b ≠ c_v := mem_pair_ne (mem_sdiff.mp hbc).1
  let Fa := (univ : Finset I) \ used c A a
  let Fb := (univ : Finset I) \ used c A b
  let Fc := (univ : Finset I) \ used c A c_v
  have hd_ab : Disjoint Fa Fb := free_disj_of_rem hA hmin hab
  have hd_ac : Disjoint Fa Fc := free_disj_of_rem hA hmin hac
  have hd_bc : Disjoint Fb Fc := free_disj_of_rem hA hmin hbc
  have hF6_card : (Fa ∪ Fb ∪ Fc).card = 6 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_ac, hd_bc⟩), card_union_of_disjoint hd_ab]
    dsimp only [Fa, Fb, Fc]; omega
  have hg_card : ((univ : Finset I) \ (Fa ∪ Fb ∪ Fc)).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), hF6_card]; decide
  obtain ⟨g, hgeq⟩ := card_eq_one.mp hg_card
  have hg_mem : g ∈ (univ : Finset I) \ (Fa ∪ Fb ∪ Fc) := hgeq ▸ mem_singleton_self g
  have hgnF : g ∉ Fa ∪ Fb ∪ Fc := (mem_sdiff.mp hg_mem).2
  have hg_used_a : g ∈ used c A a := by
    by_contra h; exact hgnF (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ g, h⟩)))
  have hg_used_b : g ∈ used c A b := by
    by_contra h; exact hgnF (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ g, h⟩)))
  have hg_used_c : g ∈ used c A c_v := by
    by_contra h; exact hgnF (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ g, h⟩))
  have hpartI : ∀ j : I, j ∈ Fa ∨ j ∈ Fb ∨ j ∈ Fc ∨ j = g := by
    intro j
    by_cases hm : j ∈ Fa ∪ Fb ∪ Fc
    · rcases mem_union.mp hm with h1 | h2
      · rcases mem_union.mp h1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h2))
    · have hjg : j ∈ ({g} : Finset I) := hgeq ▸ mem_sdiff.mpr ⟨mem_univ j, hm⟩
      exact Or.inr (Or.inr (Or.inr (mem_singleton.mp hjg)))
  -- All 3 vertices have pd = 9, td = 1, unique triples Ta, Tb, Tc!
  have hpd_td : ∀ u : V, rdeg M A u = 5 → ((univ : Finset I) \ used c A u).card = 2 →
      pd M u = 9 ∧ td M u = 1 := by
    intro u hu5 hF2
    have hu_card : (used c A u).card = 5 := by
      have := card_sdiff_of_subset (subset_univ (used c A u))
      have : (univ : Finset I).card = 7 := by decide
      omega
    have hpd9 : pd M u = 9 := by
      have h2 := pd_le_nine hM u
      by_contra hne
      have h1 := rdeg_add_used_le_of_pd hM hc hA (by omega : pd M u ≤ 8) ⟨by omega, by omega⟩
      omega
    have htd1 : td M u = 1 := by
      have := residual_split hA u; have := used_card hc hA u; omega
    exact ⟨hpd9, htd1⟩
  obtain ⟨hpda9, htda1⟩ := hpd_td a ha5 hFa2
  obtain ⟨hpdb9, htdb1⟩ := hpd_td b hb5 hFb2
  obtain ⟨hpdc9, htdc1⟩ := hpd_td c_v hc5 hFc2
  obtain ⟨Ta, hTaM, haTa, hTa3, hTaL, ha1, hTa_out, hTa_noP⟩ := unique_triple_of_pd9_td1 hL hM hpda9 htda1
  obtain ⟨Tb, hTbM, hbTb, hTb3, hTbL, hb1, hTb_out, hTb_noP⟩ := unique_triple_of_pd9_td1 hL hM hpdb9 htdb1
  obtain ⟨Tc, hTcM, hcTc, hTc3, hTcL, hc1, hTc_out, hTc_noP⟩ := unique_triple_of_pd9_td1 hL hM hpdc9 htdc1
  -- Ta, Tb, Tc are pairwise distinct because {a,b}, {a,c_v}, {b,c_v} ∈ Pairs M!
  have hb_nTa : b ∉ Ta := fun h => hTa_noP b h (mem_sdiff.mp hab).1
  have hc_nTa : c_v ∉ Ta := fun h => hTa_noP c_v h (mem_sdiff.mp hac).1
  have ha_nTb : a ∉ Tb := fun h => hTb_noP a h (by simpa [E19H4Absorb7Pd9.pair_comm] using (mem_sdiff.mp hab).1)
  have hc_nTb : c_v ∉ Tb := fun h => hTb_noP c_v h (mem_sdiff.mp hbc).1
  have ha_nTc : a ∉ Tc := fun h => hTc_noP a h (by simpa [E19H4Absorb7Pd9.pair_comm] using (mem_sdiff.mp hac).1)
  have hb_nTc : b ∉ Tc := fun h => hTc_noP b h (by simpa [E19H4Absorb7Pd9.pair_comm] using (mem_sdiff.mp hbc).1)
  have hTab : Ta ≠ Tb := fun h => hb_nTa (h ▸ hbTb)
  have hTac : Ta ≠ Tc := fun h => hc_nTa (h ▸ hcTc)
  have hTbc : Tb ≠ Tc := fun h => hc_nTb (h ▸ hcTc)
  -- By Section 2: m_L >= 10 or q_L >= 2, hence sum_rd + sum_used <= 97!
  have hmq := not_m9_q1_of_three_d1 hL hM hno6 hTaL hTbL hTcL hTa3 hTb3 hTc3 hTab hTac hTbc haTa hbTb hcTc ha1 hb1 hc1
  have hbud97 : (∑ v : V, rdeg M A v) + (∑ v : V, (used c A v).card) ≤ 97 := by
    have h1 := sum_rdeg_add_used_le_132 hL hM hc hA
    have hm := QuadFrame.enoughLarge hL
    have hq := one_le_quad_card hL
    omega
  -- Define tri = {a, b, c_v}, W = univ \ tri, pg = |{u ∈ tri | g ∈ pc A u}|
  let tri : B := {a, b, c_v}
  have htri3 : tri.card = 3 := by
    rw [card_insert_of_notMem (by simp [hab_ne, hac_ne]), card_pair hbc_ne]
  have htri_rem : ∀ u1 ∈ tri, ∀ u2 ∈ tri, u1 ≠ u2 → ({u1, u2} : B) ∈ remaining M A := by
    intro u1 h1 u2 h2 hne
    rcases (show u1 = a ∨ u1 = b ∨ u1 = c_v by simpa [tri] using h1) with h1' | h1' | h1' <;>
    rcases (show u2 = a ∨ u2 = b ∨ u2 = c_v by simpa [tri] using h2) with h2' | h2' | h2'
    · exact absurd (h1'.trans h2'.symm) hne
    · rw [h1', h2']; exact hab
    · rw [h1', h2']; exact hac
    · rw [h1', h2']; simpa [E19H4Absorb7Pd9.pair_comm] using hab
    · exact absurd (h1'.trans h2'.symm) hne
    · rw [h1', h2']; exact hbc
    · rw [h1', h2']; simpa [E19H4Absorb7Pd9.pair_comm] using hac
    · rw [h1', h2']; simpa [E19H4Absorb7Pd9.pair_comm] using hbc
    · exact absurd (h1'.trans h2'.symm) hne
  let W : B := univ \ tri
  let Upg := tri.filter fun u => g ∈ pc A u
  let pg := Upg.card
  have hpg_le3 : pg ≤ 3 := (card_le_card (filter_subset _ _)).trans_eq htri3
  -- For any u ∈ tri and j ≠ g, any A-edge ({u, w}, j) ∈ A is triggered by another vertex of tri!
  have htrig_u : ∀ u ∈ tri, ∀ w : V, ∀ j : I, j ≠ g → (({u, w} : B), j) ∈ A →
      ∃ v ∈ tri, v ≠ u ∧ ({u, v} : B) ∈ remaining M A ∧ j ∉ used c A v ∧
        4 ≤ rdeg M A w ∧ ((univ : Finset I) \ used c A u) ⊆ used c A w := by
    intro u hu w j hjg hp
    have hj_u : j ∈ used c A u := mem_union_right _ (mem_pc.mpr ⟨_, hp, by simp, rfl⟩)
    rcases (show u = a ∨ u = b ∨ u = c_v by simpa [tri] using hu) with rfl | rfl | rfl
    · rcases hpartI j with hjFa | hjFb | hjFc | rfl
      · exact absurd hj_u (mem_sdiff.mp hjFa).2
      · have h := trig_A_props hA hmin hab hb5 hp (mem_sdiff.mp hjFb).2
        exact ⟨b, by simp [tri], hab_ne.symm, hab, (mem_sdiff.mp hjFb).2, h.1, h.2⟩
      · have h := trig_A_props hA hmin hac hc5 hp (mem_sdiff.mp hjFc).2
        exact ⟨c_v, by simp [tri], hac_ne.symm, hac, (mem_sdiff.mp hjFc).2, h.1, h.2⟩
      · exact absurd rfl hjg
    · rcases hpartI j with hjFa | hjFb | hjFc | rfl
      · have h := trig_A_props hA hmin (by simpa [E19H4Absorb7Pd9.pair_comm] using hab) ha5 hp (mem_sdiff.mp hjFa).2
        exact ⟨a, by simp [tri], hab_ne, by simpa [E19H4Absorb7Pd9.pair_comm] using hab, (mem_sdiff.mp hjFa).2, h.1, h.2⟩
      · exact absurd hj_u (mem_sdiff.mp hjFb).2
      · have h := trig_A_props hA hmin hbc hc5 hp (mem_sdiff.mp hjFc).2
        exact ⟨c_v, by simp [tri], hbc_ne.symm, hbc, (mem_sdiff.mp hjFc).2, h.1, h.2⟩
      · exact absurd rfl hjg
    · rcases hpartI j with hjFa | hjFb | hjFc | rfl
      · have h := trig_A_props hA hmin (by simpa [E19H4Absorb7Pd9.pair_comm] using hac) ha5 hp (mem_sdiff.mp hjFa).2
        exact ⟨a, by simp [tri], hac_ne, by simpa [E19H4Absorb7Pd9.pair_comm] using hac, (mem_sdiff.mp hjFa).2, h.1, h.2⟩
      · have h := trig_A_props hA hmin (by simpa [E19H4Absorb7Pd9.pair_comm] using hbc) hb5 hp (mem_sdiff.mp hjFb).2
        exact ⟨b, by simp [tri], hbc_ne, by simpa [E19H4Absorb7Pd9.pair_comm] using hbc, (mem_sdiff.mp hjFb).2, h.1, h.2⟩
      · exact absurd hj_u (mem_sdiff.mp hjFc).2
      · exact absurd rfl hjg
  -- Lower bound on sum_w |used w|: 63 (pg=0), 60 (pg=1), 57 (pg=2, 3)
  have hsum_used_lb : (if pg = 0 then 63 else if pg = 1 then 60 else 57) ≤ ∑ w : V, (used c A w).card := by
    -- Part A: F_u incidences >= 18 - 2 * (1 if g ∈ pc A u else 0)
    have hFu_inc : ∀ u ∈ tri,
        (if g ∈ pc A u then 16 else 18) ≤ ∑ w : V, (used c A w ∩ ((univ : Finset I) \ used c A u)).card := by
      intro u hu
      let Fu := (univ : Finset I) \ used c A u
      have hFu2 : Fu.card = 2 := by
        rcases (show u = a ∨ u = b ∨ u = c_v by simpa [tri] using hu) with rfl | rfl | rfl <;> assumption
      have hpdu9 : pd M u = 9 := by
        rcases (show u = a ∨ u = b ∨ u = c_v by simpa [tri] using hu) with rfl | rfl | rfl <;> assumption
      have hnb9 : (nb (Pairs M) u).card = 9 := by rw [nb_card (fun e he => pair2 he)]; exact hpdu9
      by_cases hgp : g ∈ pc A u
      · simp only [hgp, ↓reduceIte]
        obtain ⟨p, hpA, hup, hpg_eq⟩ := mem_pc.mp hgp
        obtain ⟨zu, hzu, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hup
        have hzu_nb : zu ∈ nb (Pairs M) u := mem_nb.mpr (hpe ▸ (hA.1 p hpA).1)
        let S0 := (nb (Pairs M) u).erase zu
        have hS08 : S0.card = 8 := by rw [card_erase_of_mem hzu_nb, hnb9]
        have hsub : ∀ w ∈ S0, Fu ⊆ used c A w := by
          intro w hw
          obtain ⟨hwz, hwnb⟩ := mem_erase.mp hw
          rcases pair_mem_A_or_rem hA (mem_nb.mp hwnb) with hrem | ⟨j, hpj⟩
          · exact free_sub_used_of_rem hA hmin hrem
          · have hjg : j ≠ g := by
              intro h; rw [h] at hpj
              have hp1 : (({u, zu} : B), g) ∈ A := by
                have : p = ({u, zu}, g) := Prod.ext hpe hpg_eq
                rwa [← this]
              have hne : (({u, w} : B), g) ≠ (({u, zu} : B), g) := by
                intro he
                have hf : ({u, w} : B) = {u, zu} := congrArg Prod.fst he
                have hw_in : w ∈ ({u, zu} : B) := by rw [← hf]; simp
                have hwu : u ≠ w := mem_pair_ne (mem_nb.mp hwnb)
                rcases (show w = u ∨ w = zu by simpa using hw_in) with h1 | h2
                · exact hwu h1.symm
                · exact hwz h2
              exact disjoint_left.mp ((hA.2 _ hpj _ hp1 hne).2 rfl)
                (show u ∈ ({u, w} : B) by simp) (show u ∈ ({u, zu} : B) by simp)
            exact (htrig_u u hu w j hjg hpj).choose_spec.2.2.2.2.2
        calc 16 = S0.card * Fu.card := by rw [hS08, hFu2]
          _ = ∑ _w ∈ S0, Fu.card := by rw [sum_const, smul_eq_mul]
          _ = ∑ w ∈ S0, (used c A w ∩ Fu).card :=
              sum_congr rfl fun w hw => by rw [inter_eq_right.mpr (hsub w hw)]
          _ ≤ ∑ w : V, (used c A w ∩ Fu).card := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      · simp only [hgp, ↓reduceIte]
        have hsub : ∀ w ∈ nb (Pairs M) u, Fu ⊆ used c A w := by
          intro w hw
          rcases pair_mem_A_or_rem hA (mem_nb.mp hw) with hrem | ⟨j, hpj⟩
          · exact free_sub_used_of_rem hA hmin hrem
          · have hjg : j ≠ g := fun h => hgp (mem_pc.mpr ⟨_, h ▸ hpj, by simp, rfl⟩)
            exact (htrig_u u hu w j hjg hpj).choose_spec.2.2.2.2.2
        calc 18 = (nb (Pairs M) u).card * Fu.card := by rw [hnb9, hFu2]
          _ = ∑ _w ∈ nb (Pairs M) u, Fu.card := by rw [sum_const, smul_eq_mul]
          _ = ∑ w ∈ nb (Pairs M) u, (used c A w ∩ Fu).card :=
              sum_congr rfl fun w hw => by rw [inter_eq_right.mpr (hsub w hw)]
          _ ≤ ∑ w : V, (used c A w ∩ Fu).card := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    -- Part B: g incidences = |cover c g| + |P_g| >= max(3, 3*(3-pg)) + 2*pg!
    let Cg := cover c g
    let Pg := univ.filter fun w : V => g ∈ pc A w
    have hdisj_g : Disjoint Cg Pg := by
      refine disjoint_left.mpr fun w hwC hwP => ?_
      have hgtc : g ∈ tc c w := (mem_cover_iff (c := c)).mp hwC
      obtain ⟨T, hwT, hcg⟩ := mem_tc.mp hgtc
      obtain ⟨p, hpA, hwp, hpg_eq⟩ := mem_pc.mp (mem_filter.mp hwP).2
      exact disjoint_left.mp ((hA.1 p hpA).2 T (hcg.trans hpg_eq.symm)) hwT hwp
    have hCg_lb : max 3 (3 * (3 - pg)) ≤ Cg.card := by
      have hCg_ge : 3 * csz c g ≤ Cg.card := by
        unfold Cg cover csz
        rw [card_biUnion]
        · calc 3 * (cblk c g).card = ∑ _T ∈ cblk c g, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ T ∈ cblk c g, T.1.card := sum_le_sum fun T _ => (mem_filter.mp T.2).2
        · intro T1 hT1 T2 hT2 hne
          change Disjoint T1.1 T2.1
          rw [disjoint_iff_inter_eq_empty]
          by_contra hne_int
          exact hc T1 T2 hne (nonempty_iff_ne_empty.mpr hne_int)
            ((mem_filter.mp hT1).2.trans (mem_filter.mp hT2).2.symm)
      have hcsz_ge1 : 1 ≤ csz c g := hpos g
      have hcsz_ge_rem : 3 - pg ≤ csz c g := by
        -- Each u ∈ tri \ Upg has g ∈ tc c u, so its unique triple T_u lies in cblk c g, and T_a, T_b, T_c are distinct!
        let Utc := tri.filter fun u => g ∉ pc A u
        have hUtc_card : Utc.card = 3 - pg := by
          have h := card_filter_add_card_filter_not (s := tri) (p := fun u => g ∈ pc A u)
          change pg + Utc.card = tri.card at h; omega
        rw [← hUtc_card]
        have hexT : ∀ u ∈ Utc, ∃ T : ↑(Triples M), T ∈ cblk c g ∧ u ∈ T.1 := by
          intro u hu
          have hutri := (mem_filter.mp hu).1
          have hgnpc : g ∉ pc A u := (mem_filter.mp hu).2
          have hgu : g ∈ used c A u := by
            rcases (show u = a ∨ u = b ∨ u = c_v by simpa [tri] using hutri) with rfl | rfl | rfl <;> assumption
          have hgtc : g ∈ tc c u := (mem_union.mp hgu).resolve_right hgnpc
          obtain ⟨T, huT, hcg⟩ := mem_tc.mp hgtc
          exact ⟨T, mem_filter.mpr ⟨mem_attach _ _, hcg⟩, huT⟩
        choose fT hfT1 hfT2 using hexT
        have hinj : Set.InjOn (fun u => if hu : u ∈ Utc then fT u hu else ⟨Ta, hTaM⟩) Utc := by
          intro u1 hu1 u2 hu2 heq
          have hu1' : u1 ∈ Utc := hu1
          have hu2' : u2 ∈ Utc := hu2
          dsimp only at heq
          rw [dif_pos hu1', dif_pos hu2'] at heq
          by_contra hne
          have hu1_in : u1 ∈ (fT u1 hu1').1 := hfT2 u1 hu1'
          have hu2_in : u2 ∈ (fT u1 hu1').1 := heq ▸ hfT2 u2 hu2'
          have hT_L : (fT u1 hu1').1 ∈ L := QuadCore.subset hM (mem_filter.mp (fT u1 hu1').2).1
          have hP_12 : ({u1, u2} : B) ∈ Pairs M :=
            (mem_sdiff.mp (htri_rem u1 (mem_filter.mp hu1').1 u2 (mem_filter.mp hu2').1 hne)).1
          have hP_L : ({u1, u2} : B) ∈ L := QuadCore.subset hM (mem_filter.mp hP_12).1
          have hne_blk : ({u1, u2} : B) ≠ (fT u1 hu1').1 := by
            intro h
            have hc1 := congrArg Finset.card h
            have hc3 := (mem_filter.mp (fT u1 hu1').2).2
            rw [card_pair hne] at hc1; omega
          have hlin := QuadFrame.linear hL _ hP_L _ hT_L hne_blk
          have hsub : ({u1, u2} : B) ⊆ ({u1, u2} : B) ∩ (fT u1 hu1').1 := by
            intro z hz; rcases (show z = u1 ∨ z = u2 by simpa using hz) with rfl | rfl
            · exact mem_inter.mpr ⟨by simp, hu1_in⟩
            · exact mem_inter.mpr ⟨by simp, hu2_in⟩
          have h2 := card_le_card hsub; rw [card_pair hne] at h2; omega
        rw [← card_image_of_injOn hinj]
        refine card_le_card fun T hT => ?_
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hT
        rw [dif_pos hu]; exact hfT1 u hu
      exact max_le (by omega) (by omega)
    have hPg_lb : 2 * pg ≤ Pg.card := by
      let Ag := A.filter fun p => p.2 = g
      have hAg_ge : pg ≤ Ag.card := by
        have hexP : ∀ u ∈ Upg, ∃ p ∈ Ag, u ∈ p.1 := by
          intro u hu
          obtain ⟨p, hpA, hup, hpg_eq⟩ := mem_pc.mp (mem_filter.mp hu).2
          exact ⟨p, mem_filter.mpr ⟨hpA, hpg_eq⟩, hup⟩
        choose fp hfp1 hfp2 using hexP
        have hinj : Set.InjOn (fun u => if hu : u ∈ Upg then fp u hu else (∅, g)) Upg := by
          intro u1 hu1 u2 hu2 heq
          have hu1' : u1 ∈ Upg := hu1
          have hu2' : u2 ∈ Upg := hu2
          dsimp only at heq
          rw [dif_pos hu1', dif_pos hu2'] at heq
          by_contra hne
          have hpA := (mem_filter.mp (hfp1 u1 hu1')).1
          have h1 : u1 ∈ (fp u1 hu1').1 := hfp2 u1 hu1'
          have h2 : u2 ∈ (fp u1 hu1').1 := heq ▸ hfp2 u2 hu2'
          have hcard2 := pair2 (hA.1 _ hpA).1
          have heq_p : (fp u1 hu1').1 = {u1, u2} := by
            apply (eq_of_subset_of_card_le _ (by rw [hcard2, card_pair hne])).symm
            intro z hz; rcases (show z = u1 ∨ z = u2 by simpa using hz) with rfl | rfl <;> assumption
          have hrem12 : ({u1, u2} : B) ∈ remaining M A :=
            htri_rem u1 (mem_filter.mp hu1').1 u2 (mem_filter.mp hu2').1 hne
          exact (mem_sdiff.mp hrem12).2 (mem_image.mpr ⟨_, hpA, heq_p⟩)
        dsimp only [pg]; rw [← card_image_of_injOn hinj]
        refine card_le_card fun p hp => ?_
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
        rw [dif_pos hu]; exact hfp1 u hu
      have hbi_sub : Ag.biUnion Prod.fst ⊆ Pg := by
        intro w hw
        obtain ⟨p, hp, hwp⟩ := mem_biUnion.mp hw
        obtain ⟨hpA, hpg_eq⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_univ w, mem_pc.mpr ⟨p, hpA, hwp, hpg_eq⟩⟩
      have hbi_card : (Ag.biUnion Prod.fst).card = 2 * Ag.card := by
        rw [card_biUnion (fun p1 hp1 p2 hp2 hne =>
          (hA.2 p1 (mem_filter.mp hp1).1 p2 (mem_filter.mp hp2).1 hne).2
            ((mem_filter.mp hp1).2.trans (mem_filter.mp hp2).2.symm))]
        calc ∑ p ∈ Ag, p.1.card = ∑ _p ∈ Ag, 2 := sum_congr rfl fun p hp => pair2 (hA.1 p (mem_filter.mp hp).1).1
          _ = 2 * Ag.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hle := card_le_card hbi_sub
      omega
    have hg_inc : Cg.card + Pg.card ≤ ∑ w : V, (used c A w ∩ {g}).card := by
      have hsub : Cg ∪ Pg ⊆ univ.filter fun w : V => g ∈ used c A w := by
        intro w hw
        refine mem_filter.mpr ⟨mem_univ w, ?_⟩
        rcases mem_union.mp hw with hwC | hwP
        · exact mem_union_left _ ((mem_cover_iff (c := c)).mp hwC)
        · exact mem_union_right _ (mem_filter.mp hwP).2
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdisj_g] at hle
      have heq_sum : (univ.filter fun w : V => g ∈ used c A w).card = ∑ w : V, (used c A w ∩ {g}).card := by
        rw [card_eq_sum_ones, sum_filter]
        refine sum_congr rfl fun w _ => ?_
        by_cases hg_in : g ∈ used c A w
        · simp [hg_in]
        · simp [hg_in]
      omega
    -- Combine Fa, Fb, Fc, {g} partition of Fin 7!
    have hsplit_w : ∀ w : V, (used c A w).card =
        (used c A w ∩ Fa).card + (used c A w ∩ Fb).card +
        (used c A w ∩ Fc).card + (used c A w ∩ {g}).card := by
      intro w
      have h12 : Disjoint (used c A w ∩ Fa) (used c A w ∩ Fb) :=
        disjoint_left.mpr fun i h1 h2 => disjoint_left.mp hd_ab (mem_inter.mp h1).2 (mem_inter.mp h2).2
      have h123 : Disjoint ((used c A w ∩ Fa) ∪ (used c A w ∩ Fb)) (used c A w ∩ Fc) :=
        disjoint_left.mpr fun i h1 h2 => by
          rcases mem_union.mp h1 with h | h
          · exact disjoint_left.mp hd_ac (mem_inter.mp h).2 (mem_inter.mp h2).2
          · exact disjoint_left.mp hd_bc (mem_inter.mp h).2 (mem_inter.mp h2).2
      have h1234 : Disjoint ((used c A w ∩ Fa) ∪ (used c A w ∩ Fb) ∪ (used c A w ∩ Fc)) (used c A w ∩ {g}) :=
        disjoint_left.mpr fun i h1 h2 => by
          have hig : i = g := mem_singleton.mp (mem_inter.mp h2).2
          subst hig
          rcases mem_union.mp h1 with h1' | h3
          · rcases mem_union.mp h1' with h1'' | h2''
            · exact hgnF (mem_union_left _ (mem_union_left _ (mem_inter.mp h1'').2))
            · exact hgnF (mem_union_left _ (mem_union_right _ (mem_inter.mp h2'').2))
          · exact hgnF (mem_union_right _ (mem_inter.mp h3).2)
      rw [← card_union_of_disjoint h12, ← card_union_of_disjoint h123, ← card_union_of_disjoint h1234]
      congr 1; ext i; simp only [mem_union, mem_inter, mem_singleton]
      constructor
      · intro hi
        rcases hpartI i with h | h | h | rfl
        · exact Or.inl (Or.inl (Or.inl ⟨hi, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hi, h⟩))
        · exact Or.inl (Or.inr ⟨hi, h⟩)
        · exact Or.inr ⟨hi, rfl⟩
      · rintro (((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    have htot : ∑ w : V, (used c A w).card =
        (∑ w : V, (used c A w ∩ Fa).card) + (∑ w : V, (used c A w ∩ Fb).card) +
        (∑ w : V, (used c A w ∩ Fc).card) + (∑ w : V, (used c A w ∩ {g}).card) := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun w _ => hsplit_w w
    have hIa := hFu_inc a (by simp [tri])
    have hIb := hFu_inc b (by simp [tri])
    have hIc := hFu_inc c_v (by simp [tri])
    have hpg_sum : (if g ∈ pc A a then 1 else 0) + (if g ∈ pc A b then 1 else 0) + (if g ∈ pc A c_v then 1 else 0) = pg := by
      have h1 : pg = ∑ u ∈ tri, if g ∈ pc A u then 1 else 0 := by
        unfold pg Upg; rw [card_eq_sum_ones, sum_filter]
      rw [h1, sum_insert (by simp [hab_ne, hac_ne]), sum_insert (by simp [hbc_ne]), sum_singleton]
      omega
    have hIa' : (if g ∈ pc A a then 16 else 18) ≤ ∑ w : V, (used c A w ∩ Fa).card := hIa
    have hIb' : (if g ∈ pc A b then 16 else 18) ≤ ∑ w : V, (used c A w ∩ Fb).card := hIb
    have hIc' : (if g ∈ pc A c_v then 16 else 18) ≤ ∑ w : V, (used c A w ∩ Fc).card := hIc
    split_ifs at hIa' hIb' hIc' hpg_sum ⊢ <;> omega
  -- Now set up exact W-incidence partition for each u ∈ tri and w ∈ W!
  let Tof (u : V) : B := if u = a then Ta else if u = b then Tb else Tc
  have hTof_spec : ∀ u ∈ tri, (∀ w : V, w ∉ Tof u → ({u, w} : B) ∈ Pairs M) ∧
      (∀ w : V, w ∈ Tof u → ({u, w} : B) ∉ Pairs M) ∧ (Tof u).card = 3 ∧ u ∈ Tof u := by
    intro u hu
    rcases (show u = a ∨ u = b ∨ u = c_v by simpa [tri] using hu) with rfl | rfl | rfl
    · simp only [Tof, ↓reduceIte]; exact ⟨hTa_out, hTa_noP, hTa3, haTa⟩
    · simp only [Tof, hab_ne.symm, ↓reduceIte]; exact ⟨hTb_out, hTb_noP, hTb3, hbTb⟩
    · simp only [Tof, hac_ne.symm, hbc_ne.symm, ↓reduceIte]; exact ⟨hTc_out, hTc_noP, hTc3, hcTc⟩
  let tW (w : V) : ℕ := (tri.filter fun u => ∃ j : I, j ≠ g ∧ (({u, w} : B), j) ∈ A).card
  let eW (w : V) : ℕ := (tri.filter fun u => ({u, w} : B) ∈ remaining M A).card
  let gW (w : V) : ℕ := (tri.filter fun u => (({u, w} : B), g) ∈ A).card
  let TW (w : V) : ℕ := (tri.filter fun u => w ∈ Tof u).card
  have hpart_w : ∀ w ∈ W, tW w + eW w + gW w + TW w = 3 := by
    intro w hw
    have hwn : w ∉ tri := (mem_sdiff.mp hw).2
    have h1 : ∀ u ∈ tri,
        (if ∃ j : I, j ≠ g ∧ (({u, w} : B), j) ∈ A then 1 else 0) +
        (if ({u, w} : B) ∈ remaining M A then 1 else 0) +
        (if (({u, w} : B), g) ∈ A then 1 else 0) +
        (if w ∈ Tof u then 1 else 0) = 1 := by
      intro u hu
      have hspec := hTof_spec u hu
      by_cases hwT : w ∈ Tof u
      · have hnoP := hspec.2.1 w hwT
        have hnR : ({u, w} : B) ∉ remaining M A := fun h => hnoP (mem_sdiff.mp h).1
        have hnA : ∀ j : I, (({u, w} : B), j) ∉ A := fun j hp => hnoP (hA.1 _ hp).1
        have hnAg : ¬ (∃ j : I, j ≠ g ∧ (({u, w} : B), j) ∈ A) := fun ⟨j, _, hp⟩ => hnA j hp
        simp [hwT, hnR, hnA g, hnAg]
      · have hP := hspec.1 w hwT
        rcases pair_mem_A_or_rem hA hP with hrem | ⟨j, hpj⟩
        · have hnA : ∀ j : I, (({u, w} : B), j) ∉ A := fun j hp =>
            (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hp, rfl⟩)
          have hnAg : ¬ (∃ j : I, j ≠ g ∧ (({u, w} : B), j) ∈ A) := fun ⟨j, _, hp⟩ => hnA j hp
          simp [hwT, hrem, hnA g, hnAg]
        · have hnR : ({u, w} : B) ∉ remaining M A := fun h =>
            (mem_sdiff.mp h).2 (mem_image.mpr ⟨_, hpj, rfl⟩)
          by_cases hjg : j = g
          · subst hjg
            have hnAg : ¬ (∃ j' : I, j' ≠ j ∧ (({u, w} : B), j') ∈ A) := by
              rintro ⟨j', hne, hp'⟩
              exact (hA.2 _ hp' _ hpj (fun h => hne (congrArg Prod.snd h))).1 rfl
            simp [hwT, hnR, hpj, hnAg]
          · have hng : (({u, w} : B), g) ∉ A := fun hpg =>
              (hA.2 _ hpj _ hpg (fun h => hjg (congrArg Prod.snd h))).1 rfl
            have hAg : ∃ j' : I, j' ≠ g ∧ (({u, w} : B), j') ∈ A := ⟨j, hjg, hpj⟩
            simp [hwT, hnR, hng, hAg]
    have hsum : ∑ u ∈ tri, ((if ∃ j : I, j ≠ g ∧ (({u, w} : B), j) ∈ A then 1 else 0) +
        (if ({u, w} : B) ∈ remaining M A then 1 else 0) +
        (if (({u, w} : B), g) ∈ A then 1 else 0) +
        (if w ∈ Tof u then 1 else 0)) = 3 := by
      calc _ = ∑ _u ∈ tri, 1 := sum_congr rfl h1
        _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, htri3]
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at hsum
    have ht' : tW w = ∑ u ∈ tri, if ∃ j : I, j ≠ g ∧ (({u, w} : B), j) ∈ A then 1 else 0 := by
      unfold tW; rw [card_eq_sum_ones, sum_filter]
    have he' : eW w = ∑ u ∈ tri, if ({u, w} : B) ∈ remaining M A then 1 else 0 := by
      unfold eW; rw [card_eq_sum_ones, sum_filter]
    have hg' : gW w = ∑ u ∈ tri, if (({u, w} : B), g) ∈ A then 1 else 0 := by
      unfold gW; rw [card_eq_sum_ones, sum_filter]
    have hT' : TW w = ∑ u ∈ tri, if w ∈ Tof u then 1 else 0 := by
      unfold TW; rw [card_eq_sum_ones, sum_filter]
    omega
  -- Exact sums of eW and tW over W!
  have hsum_eW : ∑ w ∈ W, eW w = 9 := by
    calc ∑ w ∈ W, eW w
        = ∑ w ∈ W, ∑ u ∈ tri, if ({u, w} : B) ∈ remaining M A then 1 else 0 :=
          sum_congr rfl fun w _ => by unfold eW; rw [card_eq_sum_ones, sum_filter]
      _ = ∑ u ∈ tri, ∑ w ∈ W, if ({u, w} : B) ∈ remaining M A then 1 else 0 := sum_comm
      _ = ∑ u ∈ tri, (W.filter fun w => ({u, w} : B) ∈ remaining M A).card :=
          sum_congr rfl fun u _ => by rw [card_eq_sum_ones, sum_filter]
      _ = ∑ _u ∈ tri, 3 := by
          refine sum_congr rfl fun u hu => ?_
          have hsub : (nb (remaining M A) u) \ tri = W.filter fun w => ({u, w} : B) ∈ remaining M A := by
            ext w; simp [W, mem_nb, and_comm]
          rw [← hsub]
          have htri_u : tri.erase u ⊆ nb (remaining M A) u := by
            intro x hx
            obtain ⟨hxu, hxt⟩ := mem_erase.mp hx
            exact mem_nb.mpr (htri_rem u hu x hxt hxu.symm)
          have heq_sd : (nb (remaining M A) u) \ tri = (nb (remaining M A) u) \ (tri.erase u) := by
            ext w; simp only [mem_sdiff, mem_erase, mem_nb]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.2⟩
            · rintro ⟨h1, h2⟩; refine ⟨h1, fun hwt => h2 ⟨?_, hwt⟩⟩
              exact (mem_pair_ne (mem_sdiff.mp h1).1).symm
          rw [heq_sd, card_sdiff_of_subset htri_u, card_erase_of_mem hu, htri3,
              nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1)]
          have hru5 : PairDegree (remaining M A) u = 5 := by
            rcases (show u = a ∨ u = b ∨ u = c_v by simpa [tri] using hu) with rfl | rfl | rfl <;> assumption
          omega
      _ = 9 := by rw [sum_const, smul_eq_mul, htri3]
  have hsum_tW : ∑ w ∈ W, tW w = 12 - pg := by
    calc ∑ w ∈ W, tW w
        = ∑ w ∈ W, ∑ u ∈ tri, if ∃ j : I, j ≠ g ∧ (({u, w} : B), j) ∈ A then 1 else 0 :=
          sum_congr rfl fun w _ => by unfold tW; rw [card_eq_sum_ones, sum_filter]
      _ = ∑ u ∈ tri, ∑ w ∈ W, if ∃ j : I, j ≠ g ∧ (({u, w} : B), j) ∈ A then 1 else 0 := sum_comm
      _ = ∑ u ∈ tri, (W.filter fun w => ∃ j : I, j ≠ g ∧ (({u, w} : B), j) ∈ A).card :=
          sum_congr rfl fun u _ => by rw [card_eq_sum_ones, sum_filter]
      _ = ∑ u ∈ tri, (4 - if g ∈ pc A u then 1 else 0) := by
          refine sum_congr rfl fun u hu => ?_
          have hac4 : ac A u = 4 := by
            have hsp := residual_split hA u
            rcases (show u = a ∨ u = b ∨ u = c_v by simpa [tri] using hu) with rfl | rfl | rfl <;> omega
          have hallA : (W.filter fun w => ∃ j : I, (({u, w} : B), j) ∈ A).card = 4 := by
            have heq : W.filter (fun w => ∃ j : I, (({u, w} : B), j) ∈ A) =
                univ.filter (fun w => ∃ j : I, (({u, w} : B), j) ∈ A) := by
              ext w; simp only [mem_filter, mem_univ, true_and, W, mem_sdiff]
              constructor
              · rintro ⟨_, h⟩; exact h
              · rintro ⟨j, hp⟩
                refine ⟨fun hwt => ?_, j, hp⟩
                have hwu : w ≠ u := (mem_pair_ne (hA.1 _ hp).1).symm
                have hrem : ({u, w} : B) ∈ remaining M A := htri_rem u hu w hwt hwu.symm
                exact (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hp, rfl⟩)
            rw [heq, nbA_card_eq_ac hA, hac4]
          have hpartA : (W.filter fun w => ∃ j : I, j ≠ g ∧ (({u, w} : B), j) ∈ A).card +
              (W.filter fun w => (({u, w} : B), g) ∈ A).card = 4 := by
            rw [← hallA, ← card_union_of_disjoint]
            · congr 1; ext w; simp only [mem_union, mem_filter]
              constructor
              · rintro (⟨hw, j, _, hp⟩ | ⟨hw, hp⟩)
                · exact ⟨hw, j, hp⟩
                · exact ⟨hw, g, hp⟩
              · rintro ⟨hw, j, hp⟩
                by_cases hjg : j = g
                · exact Or.inr ⟨hw, hjg ▸ hp⟩
                · exact Or.inl ⟨hw, j, hjg, hp⟩
            · refine disjoint_left.mpr fun w h1 h2 => ?_
              obtain ⟨_, j, hjg, hp1⟩ := mem_filter.mp h1
              have hp2 := (mem_filter.mp h2).2
              exact (hA.2 _ hp1 _ hp2 (fun h => hjg (congrArg Prod.snd h))).1 rfl
          have hgcnt : (W.filter fun w => (({u, w} : B), g) ∈ A).card = if g ∈ pc A u then 1 else 0 := by
            by_cases hgp : g ∈ pc A u
            · simp only [hgp, ↓reduceIte]
              obtain ⟨p, hpA, hup, hpg_eq⟩ := mem_pc.mp hgp
              obtain ⟨zu, hzu, hpe⟩ := ends (pair2 (hA.1 p hpA).1) hup
              have hp1 : (({u, zu} : B), g) ∈ A := by
                have : p = ({u, zu}, g) := Prod.ext hpe hpg_eq
                rwa [← this]
              have hzuW : zu ∈ W := by
                refine mem_sdiff.mpr ⟨mem_univ zu, fun hzt => ?_⟩
                have hrem : ({u, zu} : B) ∈ remaining M A := htri_rem u hu zu hzt hzu.symm
                exact (mem_sdiff.mp hrem).2 (mem_image.mpr ⟨_, hp1, rfl⟩)
              have heq1 : W.filter (fun w => (({u, w} : B), g) ∈ A) = {zu} := by
                ext w; simp only [mem_filter, mem_singleton]
                constructor
                · rintro ⟨_, hpw⟩
                  by_contra hwz
                  have hne : (({u, w} : B), g) ≠ (({u, zu} : B), g) := by
                    intro he
                    have hf : ({u, w} : B) = {u, zu} := congrArg Prod.fst he
                    have hw_in : w ∈ ({u, zu} : B) := by rw [← hf]; simp
                    have hwu : u ≠ w := mem_pair_ne (hA.1 _ hpw).1
                    rcases (show w = u ∨ w = zu by simpa using hw_in) with h1 | h2
                    · exact hwu h1.symm
                    · exact hwz h2
                  exact disjoint_left.mp ((hA.2 _ hpw _ hp1 hne).2 rfl)
                    (show u ∈ ({u, w} : B) by simp) (show u ∈ ({u, zu} : B) by simp)
                · rintro rfl; exact ⟨hzuW, hp1⟩
              rw [heq1, card_singleton]
            · simp only [hgp, ↓reduceIte, card_eq_zero, eq_empty_iff_forall_notMem]
              intro w hw
              exact hgp (mem_pc.mpr ⟨_, (mem_filter.mp hw).2, by simp, rfl⟩)
          omega
      _ = 12 - pg := by
          have h1 : ∑ u ∈ tri, (4 - if g ∈ pc A u then 1 else 0) + ∑ u ∈ tri, (if g ∈ pc A u then 1 else 0) =
              ∑ _u ∈ tri, 4 := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun u _ => by split_ifs <;> omega
          have h2 : ∑ u ∈ tri, (if g ∈ pc A u then 1 else 0) = pg := by
            unfold pg Upg; rw [card_eq_sum_ones, sum_filter]
          rw [sum_const, smul_eq_mul, htri3] at h1
          omega
  -- Define Astar = {w ∈ W | 1 <= tW w}
  let Astar := W.filter fun w => 1 ≤ tW w
  let asz := Astar.card
  have hAstar_rd4 : ∀ w ∈ Astar, 4 ≤ rdeg M A w := by
    intro w hw
    obtain ⟨u, hu⟩ := card_pos.mp (mem_filter.mp hw).2
    obtain ⟨hutri, j, hjg, hp⟩ := mem_filter.mp hu
    exact (htrig_u u hutri w j hjg hp).choose_spec.2.2.2.2.1
  have heW_le_rd : ∀ w ∈ W, eW w ≤ rdeg M A w := by
    intro w _
    have hsub : tri.filter (fun u => ({u, w} : B) ∈ remaining M A) ⊆ nb (remaining M A) w := by
      intro u hu; exact mem_nb.mpr (by simpa [E19H4Absorb7Pd9.pair_comm] using (mem_filter.mp hu).2)
    exact (card_le_card hsub).trans_eq (nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1) w)
  have hsum_rd_split : ∑ v : V, rdeg M A v = 15 + (∑ w ∈ Astar, rdeg M A w) + (∑ w ∈ W \ Astar, rdeg M A w) := by
    have htri_sum : ∑ u ∈ tri, rdeg M A u = 15 := by
      rw [sum_insert (by simp [hab_ne, hac_ne]), sum_insert (by simp [hbc_ne]), sum_singleton, ha5, hb5, hc5]; rfl
    have hun1 : tri ∪ W = univ := union_sdiff_of_subset (subset_univ tri)
    have hun2 : Astar ∪ (W \ Astar) = W := union_sdiff_of_subset (filter_subset _ W)
    have hW_sum : ∑ w ∈ W, rdeg M A w = (∑ w ∈ Astar, rdeg M A w) + (∑ w ∈ W \ Astar, rdeg M A w) := by
      conv_lhs => rw [← hun2]
      exact sum_union disjoint_sdiff
    conv_lhs => rw [← hun1]
    rw [sum_union disjoint_sdiff, htri_sum, hW_sum]
    omega
  -- Key exact identity for sum_rd!
  have hsum_rd_exact : ∑ v : V, rdeg M A v =
      36 - pg + asz + (∑ w ∈ Astar, (gW w + TW w)) +
      (∑ w ∈ Astar, (rdeg M A w - 4)) + (∑ w ∈ W \ Astar, (rdeg M A w - eW w)) := by
    have hA_rd : ∑ w ∈ Astar, rdeg M A w = 4 * asz + ∑ w ∈ Astar, (rdeg M A w - 4) := by
      calc ∑ w ∈ Astar, rdeg M A w = ∑ w ∈ Astar, (4 + (rdeg M A w - 4)) :=
            sum_congr rfl fun w hw => by have := hAstar_rd4 w hw; omega
        _ = 4 * asz + ∑ w ∈ Astar, (rdeg M A w - 4) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    have hWA_rd : ∑ w ∈ W \ Astar, rdeg M A w = (∑ w ∈ W \ Astar, eW w) + (∑ w ∈ W \ Astar, (rdeg M A w - eW w)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun w hw => by have := heW_le_rd w (mem_sdiff.mp hw).1; omega
    have heW_split : (∑ w ∈ Astar, eW w) + (∑ w ∈ W \ Astar, eW w) = 9 := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ W), hsum_eW]
    have htW_Astar : ∑ w ∈ Astar, tW w = 12 - pg := by
      have h0 : ∑ w ∈ W \ Astar, tW w = 0 := by
        refine sum_eq_zero fun w hw => ?_
        have hnot : ¬ (1 ≤ tW w) := fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, h⟩)
        omega
      have hsp : (∑ w ∈ Astar, tW w) + (∑ w ∈ W \ Astar, tW w) = 12 - pg := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ W), hsum_tW]
      omega
    have hA_part : (∑ w ∈ Astar, tW w) + (∑ w ∈ Astar, eW w) + (∑ w ∈ Astar, (gW w + TW w)) = 3 * asz := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc _ = ∑ _w ∈ Astar, 3 := sum_congr rfl fun w hw => by
              have := hpart_w w (mem_filter.mp hw).1; omega
        _ = 3 * asz := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have hsum_rd_ge_4a : 15 + 4 * asz ≤ ∑ v : V, rdeg M A v := by
    have h1 : 4 * asz ≤ ∑ w ∈ Astar, rdeg M A w := by
      calc 4 * asz = ∑ _w ∈ Astar, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ w ∈ Astar, rdeg M A w := sum_le_sum hAstar_rd4
    omega
  have h3a_ge : 12 - pg ≤ 3 * asz := by
    have htW_le3 : ∀ w ∈ Astar, tW w ≤ 3 := fun w hw => by have := hpart_w w (mem_filter.mp hw).1; omega
    have h0 : ∑ w ∈ W \ Astar, tW w = 0 := by
      refine sum_eq_zero fun w hw => ?_
      have hnot : ¬ (1 ≤ tW w) := fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, h⟩)
      omega
    have hsp : (∑ w ∈ Astar, tW w) + (∑ w ∈ W \ Astar, tW w) = 12 - pg := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ W), hsum_tW]
    calc 12 - pg = ∑ w ∈ Astar, tW w := by omega
      _ ≤ ∑ _w ∈ Astar, 3 := sum_le_sum htW_le3
      _ = 3 * asz := by rw [sum_const, smul_eq_mul, mul_comm]
  -- Eliminate pg = 0 and pg = 1 immediately!
  by_cases hpg0 : pg = 0
  · simp only [hpg0, ↓reduceIte] at hsum_used_lb
    have ha4 : 4 ≤ asz := by omega
    omega
  · by_cases hpg1 : pg = 1
    · simp only [hpg1, show (1 = 0) ↔ False by decide, ↓reduceIte] at hsum_used_lb
      have ha4 : 4 ≤ asz := by omega
      have h39 : 39 ≤ ∑ v : V, rdeg M A v := by omega
      have hev := sum_rdeg_eq_two_mul (M := M) (A := A)
      omega
    · -- Now pg ∈ {2, 3}, so 57 <= sum_used and sum_rd <= 40!
      have hpg23 : pg = 2 ∨ pg = 3 := by omega
      simp only [hpg0, hpg1, ↓reduceIte] at hsum_used_lb
      have hsum_rd_le40 : ∑ v : V, rdeg M A v ≤ 40 := by omega
      -- Crucial D_9 bound: at most 2 vertices in W have pd = 9!
      let D9W := W.filter fun w => pd M w = 9
      have hD9W_le2 : D9W.card ≤ 2 := by
        have hdisj : Disjoint tri D9W := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 h1
        have hsub : tri ∪ D9W ⊆ univ.filter fun v : V => pd M v = 9 := by
          intro v hv
          refine mem_filter.mpr ⟨mem_univ v, ?_⟩
          rcases mem_union.mp hv with h1 | h2
          · rcases (show v = a ∨ v = b ∨ v = c_v by simpa [tri] using h1) with rfl | rfl | rfl <;> assumption
          · exact (mem_filter.mp h2).2
        have hle := card_le_card hsub
        rw [card_union_of_disjoint hdisj, htri3] at hle
        have h5 := card_D9_le_five hL hM
        omega
      -- Any w ∈ Astar with gW w + TW w = 0 has F_a ∪ F_b ∪ F_c ⊆ used(w), hence |used w| >= 6, hence pd(w) = 9!
      have hclean_D9 : ∀ w ∈ Astar, gW w + TW w = 0 → w ∈ D9W := by
        intro w hw h0
        have hwW : w ∈ W := (mem_filter.mp hw).1
        have hFu_sub : ∀ u ∈ tri, (univ : Finset I) \ used c A u ⊆ used c A w := by
          intro u hu
          have hspec := hTof_spec u hu
          have hwnT : w ∉ Tof u := by
            intro h
            have h1 : 1 ≤ TW w := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, h⟩⟩
            omega
          rcases pair_mem_A_or_rem hA (hspec.1 w hwnT) with hrem | ⟨j, hpj⟩
          · exact free_sub_used_of_rem hA hmin hrem
          · have hjg : j ≠ g := by
              intro h; subst h
              have h1 : 1 ≤ gW w := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hpj⟩⟩
              omega
            exact (htrig_u u hu w j hjg hpj).choose_spec.2.2.2.2.2
        have h6 : 6 ≤ (used c A w).card := by
          have hsub : Fa ∪ Fb ∪ Fc ⊆ used c A w :=
            union_subset (union_subset (hFu_sub a (by simp [tri])) (hFu_sub b (by simp [tri]))) (hFu_sub c_v (by simp [tri]))
          exact hF6_card ▸ card_le_card hsub
        have hr4 := hAstar_rd4 w hw
        have h2 := pd_le_nine hM w
        refine mem_filter.mpr ⟨hwW, ?_⟩
        by_contra hne
        have h1 := rdeg_add_used_le_of_pd hM hc hA (by omega : pd M w ≤ 8) ⟨by omega, by omega⟩
        omega
      -- Hence sum_{w ∈ Astar} (gW w + TW w) >= asz - 2!
      have hsum_gT_ge : asz - 2 ≤ ∑ w ∈ Astar, (gW w + TW w) := by
        let Bad := Astar.filter fun w => 1 ≤ gW w + TW w
        let Clean := Astar.filter fun w => gW w + TW w = 0
        have hpart : Bad.card + Clean.card = asz := by
          have h := card_filter_add_card_filter_not (s := Astar) (p := fun w => 1 ≤ gW w + TW w)
          have hcl : Astar.filter (fun w => ¬ (1 ≤ gW w + TW w)) = Clean := by
            ext w; simp only [Clean, mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
          rw [hcl] at h; exact h
        have hCl_le2 : Clean.card ≤ 2 := (card_le_card fun w hw => hclean_D9 w (mem_filter.mp hw).1 (mem_filter.mp hw).2).trans hD9W_le2
        calc asz - 2 ≤ Bad.card := by omega
          _ = ∑ _w ∈ Bad, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ w ∈ Bad, (gW w + TW w) := sum_le_sum fun w hw => (mem_filter.mp hw).2
          _ ≤ ∑ w ∈ Astar, (gW w + TW w) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      -- Step A: Show asz >= 4! (If asz = 3, pg = 3 and all 3 of Astar have tW = 3 -> Clean -> |D9W| >= 3!)
      have ha_ge4 : 4 ≤ asz := by
        by_contra! hlt4
        have ha3 : asz = 3 := by omega
        have hall_clean : Astar ⊆ D9W := by
          intro w hw
          have ht3 : tW w = 3 := by
            by_contra hne3
            have hle2 : tW w ≤ 2 := by have := hpart_w w (mem_filter.mp hw).1; omega
            have h0 : ∑ x ∈ W \ Astar, tW x = 0 := by
              refine sum_eq_zero fun x hx => ?_
              have hnot : ¬ (1 ≤ tW x) := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)
              omega
            have hsp : (∑ x ∈ Astar, tW x) + (∑ x ∈ W \ Astar, tW x) = 12 - pg := by
              rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ W), hsum_tW]
            have hlt : ∑ x ∈ Astar, tW x < ∑ _x ∈ Astar, 3 :=
              sum_lt_sum (fun x hx => by have := hpart_w x (mem_filter.mp hx).1; omega) ⟨w, hw, by omega⟩
            rw [sum_const, smul_eq_mul] at hlt; change _ < asz * 3 at hlt; omega
          have hp := hpart_w w (mem_filter.mp hw).1
          exact hclean_D9 w hw (by omega)
        have hle := card_le_card hall_clean; omega
      -- Step B: Show ∃ s ∈ W, rdeg M A s = 5! (Else S5 = tri, phi2_swap_54 gives eW >= 1 on Astar -> |D9W| >= 3!)
      have hex_s5 : ∃ s ∈ W, rdeg M A s = 5 := by
        by_contra! hno5
        have hS5_eq : S5 M A = tri := by
          ext x; simp only [S5, mem_filter, mem_univ, true_and]
          constructor
          · intro hx5
            by_contra hxn
            have := hno5 x (mem_sdiff.mpr ⟨mem_univ x, hxn⟩); omega
          · intro hxt; rcases (show x = a ∨ x = b ∨ x = c_v by simpa [tri] using hxt) with rfl | rfl | rfl <;> assumption
        have hdeg5_tri : ∀ v ∈ tri, (nb (remaining M A) v ∩ S5 M A).card = 2 := by
          intro v hv; rw [hS5_eq]
          rcases (show v = a ∨ v = b ∨ v = c_v by simpa [tri] using hv) with hv_eq | hv_eq | hv_eq
          · rw [hv_eq]
            have : nb (remaining M A) a ∩ tri = {b, c_v} := by
              ext x; simp only [mem_inter, mem_nb, tri, mem_insert, mem_singleton]
              exact ⟨by rintro ⟨hx, rfl | rfl | rfl⟩; exact absurd rfl (mem_pair_ne (mem_sdiff.mp hx).1); exact Or.inl rfl; exact Or.inr rfl,
                by rintro (rfl | rfl); exact ⟨hab, Or.inr (Or.inl rfl)⟩; exact ⟨hac, Or.inr (Or.inr rfl)⟩⟩
            rw [this, card_pair hbc_ne]
          · rw [hv_eq]
            have : nb (remaining M A) b ∩ tri = {a, c_v} := by
              ext x; simp only [mem_inter, mem_nb, tri, mem_insert, mem_singleton]
              exact ⟨by rintro ⟨hx, rfl | rfl | rfl⟩; exact Or.inl rfl; exact absurd rfl (mem_pair_ne (mem_sdiff.mp hx).1); exact Or.inr rfl,
                by rintro (rfl | rfl); exact ⟨by simpa [E19H4Absorb7Pd9.pair_comm] using hab, Or.inl rfl⟩; exact ⟨hbc, Or.inr (Or.inr rfl)⟩⟩
            rw [this, card_pair hac_ne]
          · rw [hv_eq]
            have : nb (remaining M A) c_v ∩ tri = {a, b} := by
              ext x; simp only [mem_inter, mem_nb, tri, mem_insert, mem_singleton]
              exact ⟨by rintro ⟨hx, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl (mem_pair_ne (mem_sdiff.mp hx).1),
                by rintro (rfl | rfl); exact ⟨by simpa [E19H4Absorb7Pd9.pair_comm] using hac, Or.inl rfl⟩; exact ⟨by simpa [E19H4Absorb7Pd9.pair_comm] using hbc, Or.inr (Or.inl rfl)⟩⟩
            rw [this, card_pair hab_ne]
        have heW_ge1 : ∀ w ∈ Astar, 1 ≤ eW w := by
          intro w hw
          obtain ⟨u, hu⟩ := card_pos.mp (mem_filter.mp hw).2
          obtain ⟨hutri, j, hjg, hp⟩ := mem_filter.mp hu
          obtain ⟨v, hvtri, _, huv, hjv, _, _⟩ := htrig_u u hutri w j hjg hp
          have hru5 : rdeg M A u = 5 := by
            rcases (show u = a ∨ u = b ∨ u = c_v by simpa [tri] using hutri) with rfl | rfl | rfl <;> assumption
          have hrv5 : rdeg M A v = 5 := by
            rcases (show v = a ∨ v = b ∨ v = c_v by simpa [tri] using hvtri) with rfl | rfl | rfl <;> assumption
          have hrw4 : rdeg M A w ≤ 4 := by
            have := hr5 w; have := hno5 w (mem_filter.mp hw).1; omega
          have hsw := phi2_swap_54 hA hmin2 hr5 hp huv hjv hrv5 hrw4
          have he5le := e5_le_of_phi2_le (hmin2 _ hsw.2.1) hsw.2.2.1.symm
          have heq5 := hsw.2.2.2.2
          simp only [hru5, ↓reduceIte] at heq5
          have hd2 := hdeg5_tri v hvtri
          have hle : ((nb (remaining M A) w ∩ S5 M A).erase v).card ≤ eW w := by
            rw [hS5_eq]
            refine (card_le_card (erase_subset _ _)).trans (card_le_card ?_)
            intro x hx; exact mem_filter.mpr ⟨(mem_inter.mp hx).2, by simpa [E19H4Absorb7Pd9.pair_comm] using mem_nb.mp (mem_inter.mp hx).1⟩
          omega
        have ha_le6 : asz ≤ 6 := by omega
        -- Every w ∈ Astar has tW w <= 2, and every w with tW w = 2 has gW + TW = 0 (since eW >= 1) => w ∈ D9W!
        let T2 := Astar.filter fun w => tW w = 2
        have hT2_sub : T2 ⊆ D9W := by
          intro w hw
          have hwA := (mem_filter.mp hw).1
          have ht2 := (mem_filter.mp hw).2
          have he1 := heW_ge1 w hwA
          have hp := hpart_w w (mem_filter.mp hwA).1
          exact hclean_D9 w hwA (by omega)
        have hT2_le2 : T2.card ≤ 2 := (card_le_card hT2_sub).trans hD9W_le2
        have htW_sum_le : ∑ w ∈ Astar, tW w ≤ asz + T2.card := by
          have hle : ∀ w ∈ Astar, tW w ≤ 1 + if tW w = 2 then 1 else 0 := by
            intro w hw
            have he1 := heW_ge1 w hw
            have hp := hpart_w w (mem_filter.mp hw).1
            split_ifs <;> omega
          calc ∑ w ∈ Astar, tW w ≤ ∑ w ∈ Astar, (1 + if tW w = 2 then 1 else 0) := sum_le_sum hle
            _ = asz + T2.card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_boole, Nat.cast_id]
        have htW_Astar : ∑ w ∈ Astar, tW w = 12 - pg := by
          have h0 : ∑ w ∈ W \ Astar, tW w = 0 := by
            refine sum_eq_zero fun x hx => ?_
            have hnot : ¬ (1 ≤ tW x) := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)
            omega
          have hsp : (∑ x ∈ Astar, tW x) + (∑ x ∈ W \ Astar, tW x) = 12 - pg := by
            rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ W), hsum_tW]
          omega
        omega
      -- Step C: Use s ∈ W with rdeg M A s = 5!
      obtain ⟨s, hsW, hrs5⟩ := hex_s5
      have hes_le2 : eW s ≤ 2 := by
        by_contra! hgt2
        have hes3 : eW s = 3 := by have := hpart_w s hsW; omega
        have hallE : ∀ u ∈ tri, ({u, s} : B) ∈ remaining M A := by
          have heq := eq_of_subset_of_card_le (filter_subset (fun u => ({u, s} : B) ∈ remaining M A) tri)
            (by rw [htri3]; dsimp only [eW] at hes3; omega)
          intro u hu
          have hmem : u ∈ tri.filter (fun u => ({u, s} : B) ∈ remaining M A) := heq.symm ▸ hu
          exact (mem_filter.mp hmem).2
        have h6 : 6 ≤ (used c A s).card := by
          have hsub : Fa ∪ Fb ∪ Fc ⊆ used c A s := union_subset
            (union_subset (free_sub_used_of_rem hA hmin (hallE a (by simp [tri])))
              (free_sub_used_of_rem hA hmin (hallE b (by simp [tri]))))
            (free_sub_used_of_rem hA hmin (hallE c_v (by simp [tri])))
          exact hF6_card ▸ card_le_card hsub
        have h10 := rdeg_add_used_le_ten hM hc hA s
        omega
      -- If s ∉ Astar: sum_{W \ Astar} (rdeg - eW) >= 5 - eW s >= 3 => sum_rd >= 36 - 3 + 4 + 2 + 3 = 42 > 40!
      by_cases hsA : s ∈ Astar
      · have hds1 : 1 ≤ ∑ w ∈ Astar, (rdeg M A w - 4) := by
          calc 1 = rdeg M A s - 4 := by omega
            _ ≤ ∑ w ∈ Astar, (rdeg M A w - 4) := single_le_sum (f := fun w => rdeg M A w - 4) (fun _ _ => Nat.zero_le _) hsA
        -- Now 36 - pg + asz + (asz - 2) + 1 <= 40!
        -- For pg = 2: 34 + 4 + 2 + 1 = 41 > 40! For asz >= 5: 33 + 5 + 3 + 1 = 42 > 40!
        -- So pg = 3 AND asz = 4 AND sum_{W \ Astar} (rdeg - eW) = 0!
        have hasz4 : asz = 4 := by omega
        have hpg3 : pg = 3 := by omega
        have hrest0 : ∑ w ∈ W \ Astar, (rdeg M A w - eW w) = 0 := by omega
        -- Hence every w ∈ W \ Astar has rdeg w = eW w, so NO E-edge between s and W \ Astar!
        have hno_edge_out : ∀ w ∈ W \ Astar, ({s, w} : B) ∉ remaining M A := by
          intro w hw hsw
          have h0 : rdeg M A w - eW w = 0 := (sum_eq_zero_iff.mp hrest0) w hw
          have hsub : insert s (tri.filter fun u => ({u, w} : B) ∈ remaining M A) ⊆ nb (remaining M A) w := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · exact mem_nb.mpr (by simpa [E19H4Absorb7Pd9.pair_comm] using hsw)
            · exact mem_nb.mpr (by simpa [E19H4Absorb7Pd9.pair_comm] using (mem_filter.mp hx').2)
          have hsn : s ∉ tri.filter fun u => ({u, w} : B) ∈ remaining M A := fun h =>
            (mem_sdiff.mp hsW).2 (mem_filter.mp h).1
          have hle := card_le_card hsub
          rw [card_insert_of_notMem hsn, nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1)] at hle
          change eW w + 1 ≤ rdeg M A w at hle; omega
        -- So all 5 E-neighbors of s lie in tri ∪ Astar.erase s, with eW s in tri and <= 3 in Astar.erase s!
        have hnb_sub : nb (remaining M A) s ⊆ (tri.filter fun u => ({u, s} : B) ∈ remaining M A) ∪ (Astar.erase s) := by
          intro x hx
          have hsx := mem_nb.mp hx
          have hxs : x ≠ s := (mem_pair_ne (mem_sdiff.mp hsx).1).symm
          by_cases hxt : x ∈ tri
          · exact mem_union_left _ (mem_filter.mpr ⟨hxt, by simpa [E19H4Absorb7Pd9.pair_comm] using hsx⟩)
          · have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_univ x, hxt⟩
            by_cases hxA : x ∈ Astar
            · exact mem_union_right _ (mem_erase.mpr ⟨hxs, hxA⟩)
            · exact absurd hsx (hno_edge_out x (mem_sdiff.mpr ⟨hxW, hxA⟩))
        have h5_le := card_le_card hnb_sub
        rw [nb_card (E := remaining M A) (fun e he => pair2 (mem_sdiff.mp he).1)] at h5_le
        have hun_le := card_union_le (tri.filter fun u => ({u, s} : B) ∈ remaining M A) (Astar.erase s)
        rw [card_erase_of_mem hsA] at hun_le
        have hes_ge2 : 2 ≤ eW s := by change rdeg M A s ≤ _ at h5_le; dsimp only [eW]; omega
        -- Also 1 <= tW s (since s ∈ Astar) AND 1 <= gW s + TW s (since rdeg s = 5 => |used s| <= 5 => not clean!)
        have hts_ge1 : 1 ≤ tW s := (mem_filter.mp hsA).2
        have hgTs_ge1 : 1 ≤ gW s + TW s := by
          by_contra! h0
          have h0' : gW s + TW s = 0 := by omega
          have hFu_sub : ∀ u ∈ tri, (univ : Finset I) \ used c A u ⊆ used c A s := by
            intro u hu
            have hspec := hTof_spec u hu
            have hsnT : s ∉ Tof u := fun h => by
              have h1 : 1 ≤ TW s := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, h⟩⟩; omega
            rcases pair_mem_A_or_rem hA (hspec.1 s hsnT) with hrem | ⟨j, hpj⟩
            · exact free_sub_used_of_rem hA hmin hrem
            · have hjg : j ≠ g := fun h => by
                have h1 : 1 ≤ gW s := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, h ▸ hpj⟩⟩; omega
              exact (htrig_u u hu s j hjg hpj).choose_spec.2.2.2.2.2
          have h6 : 6 ≤ (used c A s).card := by
            have hsub : Fa ∪ Fb ∪ Fc ⊆ used c A s :=
              union_subset (union_subset (hFu_sub a (by simp [tri])) (hFu_sub b (by simp [tri]))) (hFu_sub c_v (by simp [tri]))
            exact hF6_card ▸ card_le_card hsub
          have h10 := rdeg_add_used_le_ten hM hc hA s
          omega
        have hps := hpart_w s hsW
        omega
      · have hds3 : 3 ≤ ∑ w ∈ W \ Astar, (rdeg M A w - eW w) := by
          calc 3 ≤ rdeg M A s - eW s := by omega
            _ ≤ ∑ w ∈ W \ Astar, (rdeg M A w - eW w) :=
                single_le_sum (f := fun w => rdeg M A w - eW w) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hsW, hsA⟩)
        omega

-- ============================================================
-- Section 5: Combine Case 1 & Case 2 -> OMA.solution
-- ============================================================

theorem no_c3 {L M : S} (hL : QuadFrame L) (hM : QuadCore L M)
    (hno6 : ¬ ∃ c6 : Paint M 6, Proper c6)
    {c : Paint M 7} (hc : Proper c) (hpos : ∀ i : I, 1 ≤ csz c i)
    {A : Assign} (hA : Valid c A)
    (hmin2 : ∀ D, Valid c D → phi2 M A ≤ phi2 M D)
    (hr5 : ∀ v, rdeg M A v ≤ 5)
    (f : Fin 3 → V) (hC : IsChordlessCycle M A 3 f) : False := by
  have hmin : ∀ D, Valid c D → phi M A ≤ phi M D := fun D hD => phi_le_of_phi2_le (hmin2 D hD)
  let a := f 0
  let b := f 1
  let c_v := f 2
  have ha5 : rdeg M A a = 5 := hC.2.2.1 0
  have hb5 : rdeg M A b = 5 := hC.2.2.1 1
  have hc5 : rdeg M A c_v = 5 := hC.2.2.1 2
  have hab : ({a, b} : B) ∈ remaining M A := (hC.2.2.2 0 1).mpr (Or.inl rfl)
  have hbc : ({b, c_v} : B) ∈ remaining M A := (hC.2.2.2 1 2).mpr (Or.inl rfl)
  have hac : ({a, c_v} : B) ∈ remaining M A := (hC.2.2.2 0 2).mpr (Or.inr rfl)
  let Fa := (univ : Finset I) \ used c A a
  let Fb := (univ : Finset I) \ used c A b
  let Fc := (univ : Finset I) \ used c A c_v
  have hd_ab : Disjoint Fa Fb := free_disj_of_rem hA hmin hab
  have hd_ac : Disjoint Fa Fc := free_disj_of_rem hA hmin hac
  have hd_bc : Disjoint Fb Fc := free_disj_of_rem hA hmin hbc
  have hsum_le7 : Fa.card + Fb.card + Fc.card ≤ 7 := by
    rw [← card_union_of_disjoint hd_ab, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_ac, hd_bc⟩)]
    exact (card_le_card (subset_univ _)).trans_eq (by decide)
  have hFa_ge2 : 2 ≤ Fa.card := free_card_ge_two_of_rdeg5 hM hc hA ha5
  have hFb_ge2 : 2 ≤ Fb.card := free_card_ge_two_of_rdeg5 hM hc hA hb5
  have hFc_ge2 : 2 ≤ Fc.card := free_card_ge_two_of_rdeg5 hM hc hA hc5
  by_cases hFa2 : Fa.card = 2
  · by_cases hFb2 : Fb.card = 2
    · by_cases hFc2 : Fc.card = 2
      · exact no_c3_case2 hL hM hno6 hc hpos hA hmin2 hr5 hab hac hbc ha5 hb5 hc5 hFa2 hFb2 hFc2
      · have hFc3 : Fc.card = 3 := by omega
        exact no_c3_case1 hL hM hc hA hmin2 hr5 hab hac hbc ha5 hb5 hc5 hFa2 hFb2 hFc3
    · have hFb3 : Fb.card = 3 := by omega
      have hFc2 : Fc.card = 2 := by omega
      exact no_c3_case1 hL hM hc hA hmin2 hr5 hac hab (by simpa [E19H4Absorb7Pd9.pair_comm] using hbc) ha5 hc5 hb5 hFa2 hFc2 hFb3
  · have hFa3 : Fa.card = 3 := by omega
    have hFb2 : Fb.card = 2 := by omega
    have hFc2 : Fc.card = 2 := by omega
    exact no_c3_case1 hL hM hc hA hmin2 hr5 hbc (by simpa [E19H4Absorb7Pd9.pair_comm] using hab) (by simpa [E19H4Absorb7Pd9.pair_comm] using hac)
      hb5 hc5 ha5 hFb2 hFc2 hFa3

end E19H4NoC3

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro L M hL hM _ hno6 c hc _ hpos A hA hmin2 hr5 f hC
  exact E19H4NoC3.no_c3 hL hM hno6 hc hpos hA hmin2 hr5 f hC


