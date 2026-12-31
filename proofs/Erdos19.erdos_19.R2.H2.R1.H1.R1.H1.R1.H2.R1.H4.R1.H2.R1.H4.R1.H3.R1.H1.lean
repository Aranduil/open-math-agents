import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-!
# Proof of `P.H2.R1.H4.R1.H3.R1.H1` (Rigid `8`-on-`8` and `11`-on-`9` Cases)
-/

namespace E19H2H4H3Shared

open private Point Block Space TSet PSet deg Linear G11 V11 nb
  Compatible Compatible.mk Compatible.pairs Compatible.matching Compatible.avoids Compatible.unique
  Absorbed Colorable BaseHyp BaseHyp.size BaseHyp.linear BaseHyp.covers BaseHyp.maxSize
  BaseHyp.cone BaseHyp.supp BaseHyp.m_ge12 BaseHyp.m_le13 RigidCase
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1

open Finset
open scoped Classical

/- ## Section 8b: Explicit 8-on-8 and 11-on-9 Solvers -/

private lemma forest_of_eight_on_eight_sub {L H E : Space} {Q B : Block}
    (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hHT : H ⊆ TSet L) (hEP : E ⊆ PSet L)
    (hQ8 : Q.card = 8) (hsubH : ∀ a ∈ H, a ⊆ Q) (hdegH : ∀ q ∈ Q, deg H q = 3)
    (hBQ : B ⊆ Q) (hne : B.Nonempty) :
    ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  obtain ⟨x, hxB⟩ := hne
  refine ⟨x, hxB, ?_⟩
  have hxQ : x ∈ Q := hBQ hxB
  let Sx := H.filter fun a => x ∈ a
  have hSx3 : Sx.card = 3 := hdegH x hxQ
  let cov := Sx.biUnion fun a => a.erase x
  have hcov_sub : cov ⊆ Q.erase x := by
    intro y hy
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hya).1, hsubH a (mem_filter.mp ha).1 (mem_erase.mp hya).2⟩
  have hcov_card : cov.card = 6 := by
    rw [card_biUnion]
    · rw [sum_congr rfl fun a ha => by
            rw [card_erase_of_mem (mem_filter.mp ha).2,
              triple_card_eq3 hmax (hHT (mem_filter.mp ha).1)],
        sum_const, smul_eq_mul, hSx3]
    · intro a ha b hb hab
      change Disjoint (a.erase x) (b.erase x)
      rw [disjoint_left]; intro y hya hyb
      have hsub : ({x, y} : Block) ⊆ a ∩ b := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hya).2, (mem_erase.mp hyb).2⟩
      have h2 : 2 ≤ (a ∩ b).card := by
        have hp : ({x, y} : Block).card = 2 := card_pair (Ne.symm (mem_erase.mp hya).1)
        exact hp ▸ card_le_card hsub
      have := hlin a (mem_filter.mp (hHT (mem_filter.mp ha).1)).1
        b (mem_filter.mp (hHT (mem_filter.mp hb).1)).1 hab
      omega
  have hrem_card : ((Q.erase x) \ cov).card = 1 := by
    rw [card_sdiff_of_subset hcov_sub, card_erase_of_mem hxQ, hQ8, hcov_card]
  let Ex := E.filter fun e => x ∈ e ∧ e ⊆ B
  let pick (e : Block) : Point := if h : (e.erase x).Nonempty then (e.erase x).min' h else x
  have hEx_le : Ex.card ≤ ((Q.erase x) \ cov).card := by
    refine card_le_card_of_injOn pick ?_ ?_
    · intro e he
      have heE := (mem_filter.mp he).1
      have hxe := (mem_filter.mp he).2.1
      have heB := (mem_filter.mp he).2.2
      have he2 : e.card = 2 := (mem_filter.mp (hEP heE)).2
      have hne' : (e.erase x).Nonempty := by
        rw [← card_pos, card_erase_of_mem hxe, he2]; omega
      have hpk : pick e = (e.erase x).min' hne' := dif_pos hne'
      rw [hpk]
      set y := (e.erase x).min' hne'
      have hy_er : y ∈ e.erase x := min'_mem _ hne'
      have hyx : y ≠ x := (mem_erase.mp hy_er).1
      have hye : y ∈ e := (mem_erase.mp hy_er).2
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyx, hBQ (heB hye)⟩, ?_⟩
      intro hy_cov
      obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy_cov
      have haT := hHT (mem_filter.mp ha).1
      have ha3 : a.card = 3 := triple_card_eq3 hmax haT
      have hea : e ≠ a := fun h => by rw [h] at he2; omega
      have hsub : ({x, y} : Block) ⊆ e ∩ a := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨hxe, (mem_filter.mp ha).2⟩
        · exact mem_inter.mpr ⟨hye, (mem_erase.mp hya).2⟩
      have h2 : 2 ≤ (e ∩ a).card := by
        have hp : ({x, y} : Block).card = 2 := card_pair hyx.symm
        exact hp ▸ card_le_card hsub
      have := hlin e (mem_filter.mp (hEP heE)).1 a (mem_filter.mp haT).1 hea
      omega
    · intro e1 he1 e2 he2 heq
      have h12 : e1.card = 2 := (mem_filter.mp (hEP (mem_filter.mp he1).1)).2
      have h22 : e2.card = 2 := (mem_filter.mp (hEP (mem_filter.mp he2).1)).2
      have hx1 : x ∈ e1 := (mem_filter.mp he1).2.1
      have hx2 : x ∈ e2 := (mem_filter.mp he2).2.1
      have hc1 : (e1.erase x).card = 1 := by rw [card_erase_of_mem hx1, h12]
      have hc2 : (e2.erase x).card = 1 := by rw [card_erase_of_mem hx2, h22]
      obtain ⟨y1, hy1⟩ := card_eq_one.mp hc1
      obtain ⟨y2, hy2⟩ := card_eq_one.mp hc2
      have hne1 : (e1.erase x).Nonempty := by rw [hy1]; exact singleton_nonempty y1
      have hne2 : (e2.erase x).Nonempty := by rw [hy2]; exact singleton_nonempty y2
      have hp1 : pick e1 = y1 := by simp [pick, hne1, hy1]
      have hp2 : pick e2 = y2 := by simp [pick, hne2, hy2]
      have hy12 : y1 = y2 := hp1.symm.trans (heq.trans hp2)
      have he1_eq : e1 = insert x (e1.erase x) := (insert_erase hx1).symm
      have he2_eq : e2 = insert x (e2.erase x) := (insert_erase hx2).symm
      rw [he1_eq, he2_eq, hy1, hy2, hy12]
  exact hEx_le.trans hrem_card.le

/-- Solver for `m = 12`, `R = {u₁, u₂, u₃}` all of degree `2` forming a triple `t₀ = {u₁, u₂, u₃}`
    with `8` triples inside `Q = V11 \ R`. -/
private lemma solve_n3_eq_8_I3 {L : Space} {v₀ u₁ u₂ u₃ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hm12 : (TSet L).card = 12)
    (hu1 : u₁ ∈ V11 v₀) (hu2 : u₂ ∈ V11 v₀) (hu3 : u₃ ∈ V11 v₀)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hd1 : deg (TSet L) u₁ = 2) (hd2 : deg (TSet L) u₂ = 2) (hd3 : deg (TSet L) u₃ = 2)
    (ht0 : ({u₁, u₂, u₃} : Block) ∈ TSet L)
    (hTQ : ((TSet L).filter fun t => t ⊆ V11 v₀ \ {u₁, u₂, u₃}).card = 8) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let t₀ : Block := {u₁, u₂, u₃}
  let Q : Block := V11 v₀ \ t₀
  let TQ : Space := (TSet L).filter fun t => t ⊆ Q
  have hv01 : u₁ ≠ v₀ := (mem_erase.mp hu1).1
  have hv02 : u₂ ≠ v₀ := (mem_erase.mp hu2).1
  have hv03 : u₃ ≠ v₀ := (mem_erase.mp hu3).1
  have hd0 : deg (TSet L) v₀ = 0 := by
    rw [deg, card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  have ht0_sub : t₀ ⊆ V11 v₀ := by
    intro x hx; simp only [t₀, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have ht0_card : t₀.card = 3 := triple_card_eq3 hmax ht0
  have hQ8 : Q.card = 8 := by
    rw [card_sdiff_of_subset ht0_sub]; dsimp only [V11]
    rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin, ht0_card]
  have hTQ_sub : TQ ⊆ TSet L := filter_subset _ _
  have hTQ_3 : ∀ a ∈ TQ, a.card = 3 := fun a ha => triple_card_eq3 hmax (hTQ_sub ha)
  have hTQ_lin : Linear TQ := fun a ha b hb =>
    hlin a (mem_filter.mp (hTQ_sub ha)).1 b (mem_filter.mp (hTQ_sub hb)).1
  have hTQ_inQ : ∀ a ∈ TQ, a ⊆ Q := fun a ha => (mem_filter.mp ha).2
  obtain ⟨hdegQ, P, hPsub, hPcard, hPdisj, hPpair, hPbi⟩ :=
    eight_on_eight_four_classes hTQ hQ8 hTQ_3 hTQ_lin hTQ_inQ
  -- Unique other triple for each u_j
  have hex_other : ∀ u ∈ t₀, deg (TSet L) u = 2 →
      ∃ t ∈ TSet L, t ≠ t₀ ∧ u ∈ t ∧ (∀ x ∈ t, x ≠ u → x ∈ Q) := by
    intro u hu hdu
    have hcard : (((TSet L).filter fun t => u ∈ t).erase t₀).card = 1 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨ht0, hu⟩)]; exact congrArg (· - 1) hdu
    obtain ⟨t, ht⟩ := card_eq_one.mp hcard
    have htm : t ∈ ((TSet L).filter fun t => u ∈ t).erase t₀ := by rw [ht]; exact mem_singleton_self t
    obtain ⟨hne, htf⟩ := mem_erase.mp htm
    obtain ⟨htT, hut⟩ := mem_filter.mp htf
    refine ⟨t, htT, hne, hut, ?_⟩
    intro x hxt hxu
    have hxv0 : x ≠ v₀ := by
      intro h; subst h
      have := hv₀ t (mem_filter.mp htT).1 hxt
      have := triple_card_eq3 hmax htT; omega
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv0, mem_univ x⟩, ?_⟩
    intro hxt0
    have hsub : ({u, x} : Block) ⊆ t ∩ t₀ := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨hut, hu⟩
      · exact mem_inter.mpr ⟨hxt, hxt0⟩
    have h2 : 2 ≤ (t ∩ t₀).card := by
      have hp : ({u, x} : Block).card = 2 := card_pair hxu.symm
      exact hp ▸ card_le_card hsub
    have := hlin t (mem_filter.mp htT).1 t₀ (mem_filter.mp ht0).1 hne
    omega
  obtain ⟨t₁, ht1T, ht10, hu1t1, ht1Q⟩ := hex_other u₁ (by simp [t₀]) hd1
  obtain ⟨t₂, ht2T, ht20, hu2t2, ht2Q⟩ := hex_other u₂ (by simp [t₀]) hd2
  obtain ⟨t₃, ht3T, ht30, hu3t3, ht3Q⟩ := hex_other u₃ (by simp [t₀]) hd3
  have ht1_not_u2 : u₂ ∉ t₁ := fun h => (mem_sdiff.mp (ht1Q u₂ h h12.symm)).2 (by simp [t₀])
  have ht1_not_u3 : u₃ ∉ t₁ := fun h => (mem_sdiff.mp (ht1Q u₃ h h13.symm)).2 (by simp [t₀])
  have ht2_not_u1 : u₁ ∉ t₂ := fun h => (mem_sdiff.mp (ht2Q u₁ h h12)).2 (by simp [t₀])
  have ht2_not_u3 : u₃ ∉ t₂ := fun h => (mem_sdiff.mp (ht2Q u₃ h h23.symm)).2 (by simp [t₀])
  have ht3_not_u1 : u₁ ∉ t₃ := fun h => (mem_sdiff.mp (ht3Q u₁ h h13)).2 (by simp [t₀])
  have ht3_not_u2 : u₂ ∉ t₃ := fun h => (mem_sdiff.mp (ht3Q u₂ h h23)).2 (by simp [t₀])
  have ht12 : t₁ ≠ t₂ := fun h => ht1_not_u2 (h ▸ hu2t2)
  have ht13 : t₁ ≠ t₃ := fun h => ht1_not_u3 (h ▸ hu3t3)
  have ht23 : t₂ ≠ t₃ := fun h => ht2_not_u3 (h ▸ hu3t3)
  have hnotTQ : ∀ t, (∃ u ∈ t₀, u ∈ t) → t ∉ TQ := by
    rintro t ⟨u, hut0, hut⟩ htQ
    exact (mem_sdiff.mp (hTQ_inQ t htQ hut)).2 hut0
  have ht0_notQ : t₀ ∉ TQ := hnotTQ t₀ ⟨u₁, by simp [t₀], by simp [t₀]⟩
  have ht1_notQ : t₁ ∉ TQ := hnotTQ t₁ ⟨u₁, by simp [t₀], hu1t1⟩
  have ht2_notQ : t₂ ∉ TQ := hnotTQ t₂ ⟨u₂, by simp [t₀], hu2t2⟩
  have ht3_notQ : t₃ ∉ TQ := hnotTQ t₃ ⟨u₃, by simp [t₀], hu3t3⟩
  have hT_eq : TSet L = insert t₀ (insert t₁ (insert t₂ (insert t₃ TQ))) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      by_cases haQ : a ⊆ Q
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨ha, haQ⟩))))
      · obtain ⟨x, hxa, hxnotQ⟩ := not_subset.mp haQ
        have hxv0 : x ≠ v₀ := fun h => by
          subst h; have := hv₀ a (mem_filter.mp ha).1 hxa; have := triple_card_eq3 hmax ha; omega
        have hxt0 : x ∈ t₀ := by
          by_contra h
          exact hxnotQ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv0, mem_univ x⟩, h⟩)
        simp only [t₀, mem_insert, mem_singleton] at hxt0
        have hunq : ∀ u, deg (TSet L) u = 2 → u ∈ t₀ → ∀ tu ∈ TSet L, tu ≠ t₀ → u ∈ tu →
            u ∈ a → a = t₀ ∨ a = tu := by
          intro u hdu hut0 tu htuT htu0 hutu hua
          have hsub2 : ({t₀, tu} : Space) ⊆ (TSet L).filter fun t => u ∈ t := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_filter.mpr ⟨ht0, hut0⟩
            · exact mem_filter.mpr ⟨htuT, hutu⟩
          have heq2 : ({t₀, tu} : Space) = (TSet L).filter fun t => u ∈ t :=
            eq_of_subset_of_card_le hsub2 (by rw [card_pair htu0.symm]; exact hdu.le)
          have ham : a ∈ ({t₀, tu} : Space) := heq2 ▸ mem_filter.mpr ⟨ha, hua⟩
          simpa only [mem_insert, mem_singleton] using ham
        rcases hxt0 with h | h | h
        · rw [h] at hxa; rcases hunq u₁ hd1 (mem_insert_self _ _) t₁ ht1T ht10 hu1t1 hxa with h | h <;> rw [h] <;> simp
        · rw [h] at hxa; rcases hunq u₂ hd2 (mem_insert_of_mem (mem_insert_self _ _)) t₂ ht2T ht20 hu2t2 hxa with h | h <;> rw [h] <;> simp
        · rw [h] at hxa; rcases hunq u₃ hd3 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))) t₃ ht3T ht30 hu3t3 hxa with h | h <;> rw [h] <;> simp
    · rw [card_insert_of_notMem (by simp [ht10.symm, ht20.symm, ht30.symm, ht0_notQ]),
        card_insert_of_notMem (by simp [ht12, ht13, ht1_notQ]),
        card_insert_of_notMem (by simp [ht23, ht2_notQ]),
        card_insert_of_notMem ht3_notQ, hTQ, hm12]
  -- Pair membership helpers for u_j to Q \ t_j
  have hpair_u : ∀ u ∈ t₀, deg (TSet L) u = 2 → ∀ tu ∈ TSet L, tu ≠ t₀ → u ∈ tu →
      ∀ q ∈ Q, q ∉ tu → ({u, q} : Block) ∈ PSet L := by
    intro u hut0 hdu tu htuT htu0 hutu q hqQ hqtu
    have huq : u ≠ q := fun h => (mem_sdiff.mp hqQ).2 (h ▸ hut0)
    refine pair_mem_of_not_in_triple hsize hlin hcov huq ?_
    intro a haT hsub_a
    have hua : u ∈ a := hsub_a (by simp)
    have hqa : q ∈ a := hsub_a (by simp)
    have hsub2 : ({t₀, tu} : Space) ⊆ (TSet L).filter fun t => u ∈ t := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨ht0, hut0⟩
      · exact mem_filter.mpr ⟨htuT, hutu⟩
    have heq2 : ({t₀, tu} : Space) = (TSet L).filter fun t => u ∈ t :=
      eq_of_subset_of_card_le hsub2 (by rw [card_pair htu0.symm]; exact hdu.le)
    have ham : a ∈ ({t₀, tu} : Space) := heq2 ▸ mem_filter.mpr ⟨haT, hua⟩
    simp only [mem_insert, mem_singleton] at ham
    rcases ham with rfl | rfl
    · exact (mem_sdiff.mp hqQ).2 hqa
    · exact hqtu hqa
  have ht1_cap : (t₁ ∩ Q).card = 2 := by
    have heq : t₁ ∩ Q = t₁.erase u₁ := by
      ext x; simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => (mem_sdiff.mp h2).2 (by simp [t₀, h]), h1⟩,
        fun ⟨h1, h2⟩ => ⟨h2, ht1Q x h2 h1⟩⟩
    rw [heq, card_erase_of_mem hu1t1, triple_card_eq3 hmax ht1T]
  have ht2_cap : (t₂ ∩ Q).card = 2 := by
    have heq : t₂ ∩ Q = t₂.erase u₂ := by
      ext x; simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => (mem_sdiff.mp h2).2 (by simp [t₀, h]), h1⟩,
        fun ⟨h1, h2⟩ => ⟨h2, ht2Q x h2 h1⟩⟩
    rw [heq, card_erase_of_mem hu2t2, triple_card_eq3 hmax ht2T]
  have ht3_cap : (t₃ ∩ Q).card = 2 := by
    have heq : t₃ ∩ Q = t₃.erase u₃ := by
      ext x; simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => (mem_sdiff.mp h2).2 (by simp [t₀, h]), h1⟩,
        fun ⟨h1, h2⟩ => ⟨h2, ht3Q x h2 h1⟩⟩
    rw [heq, card_erase_of_mem hu3t3, triple_card_eq3 hmax ht3T]
  -- Pick free points in Q
  have hP0_bi_card : ((P 0).biUnion id).card = 6 := by
    rw [card_biUnion]
    · change ∑ a ∈ P 0, a.card = 6
      rw [sum_congr rfl fun a ha => hTQ_3 a (hPsub 0 ha), sum_const, smul_eq_mul, hPcard 0]
    · intro a ha b hb hab; exact hPdisj 0 a ha b hb hab
  have hP0_bi_sub : (P 0).biUnion id ⊆ Q := by
    intro x hx; obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx; exact hTQ_inQ a (hPsub 0 ha) hxa
  obtain ⟨a₀, ha₀_mem⟩ := nonempty_of_ne_empty (s := Q \ (P 0).biUnion id) (by
    intro h; have := congrArg card h; rw [card_sdiff_of_subset hP0_bi_sub, hQ8, hP0_bi_card] at this; simp at this)
  have ha₀Q : a₀ ∈ Q := (mem_sdiff.mp ha₀_mem).1
  have ha₀P0 : a₀ ∉ (P 0).biUnion id := (mem_sdiff.mp ha₀_mem).2
  have hex_pt : ∀ (forb : Block), (forb ∩ Q).card < 8 → ∃ x ∈ Q, x ∉ forb := by
    intro forb hlt
    have hpos : 0 < (Q \ (forb ∩ Q)).card := by
      rw [card_sdiff_of_subset inter_subset_right, hQ8]; omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact ⟨x, (mem_sdiff.mp hx).1, fun hf => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hf, (mem_sdiff.mp hx).1⟩)⟩
  have hcap_un : ∀ (A B : Block), ((A ∪ B) ∩ Q).card ≤ (A ∩ Q).card + (B ∩ Q).card := by
    intro A B; rw [union_inter_distrib_right]; exact card_union_le _ _
  have hcap_ins : ∀ (x : Point) (A : Block), ((insert x A) ∩ Q).card ≤ (A ∩ Q).card + 1 := by
    intro x A
    calc ((insert x A) ∩ Q).card = (({x} ∪ A) ∩ Q).card := by rw [singleton_union]
      _ ≤ ({x} ∩ Q).card + (A ∩ Q).card := hcap_un _ _
      _ ≤ 1 + (A ∩ Q).card := by gcongr; exact (card_le_card inter_subset_left).trans (by simp)
      _ = (A ∩ Q).card + 1 := Nat.add_comm _ _
  -- Color 4 (t₁): p₂ ∈ Q \ (t₁ ∪ t₂), p₃ ∈ Q \ (t₁ ∪ t₃ ∪ {p₂}), p₀ ∈ Q \ (t₁ ∪ {p₂, p₃, a₀})
  obtain ⟨p₂, hp2Q, hp2_f⟩ := hex_pt (t₁ ∪ t₂) (by have := hcap_un t₁ t₂; omega)
  obtain ⟨p₃, hp3Q, hp3_f⟩ := hex_pt (insert p₂ (t₁ ∪ t₃)) (by
    have := hcap_ins p₂ (t₁ ∪ t₃); have := hcap_un t₁ t₃; omega)
  obtain ⟨p₀, hp0Q, hp0_f⟩ := hex_pt (insert a₀ (insert p₃ (insert p₂ t₁))) (by
    have := hcap_ins a₀ (insert p₃ (insert p₂ t₁))
    have := hcap_ins p₃ (insert p₂ t₁); have := hcap_ins p₂ t₁; omega)
  -- Color 5 (t₂): q₁ ∈ Q \ (t₂ ∪ t₁), q₃ ∈ Q \ (t₂ ∪ t₃ ∪ {q₁, p₃}), q₀ ∈ Q \ (t₂ ∪ {q₁, q₃, a₀, p₀})
  obtain ⟨q₁, hq1Q, hq1_f⟩ := hex_pt (t₂ ∪ t₁) (by have := hcap_un t₂ t₁; omega)
  obtain ⟨q₃, hq3Q, hq3_f⟩ := hex_pt (insert p₃ (insert q₁ (t₂ ∪ t₃))) (by
    have := hcap_ins p₃ (insert q₁ (t₂ ∪ t₃)); have := hcap_ins q₁ (t₂ ∪ t₃)
    have := hcap_un t₂ t₃; omega)
  obtain ⟨q₀, hq0Q, hq0_f⟩ := hex_pt (insert p₀ (insert a₀ (insert q₃ (insert q₁ t₂)))) (by
    have := hcap_ins p₀ (insert a₀ (insert q₃ (insert q₁ t₂)))
    have := hcap_ins a₀ (insert q₃ (insert q₁ t₂))
    have := hcap_ins q₃ (insert q₁ t₂); have := hcap_ins q₁ t₂; omega)
  -- Color 6 (t₃): r₁ ∈ Q \ (t₃ ∪ t₁ ∪ {q₁}), r₂ ∈ Q \ (t₃ ∪ t₂ ∪ {r₁, p₂}), r₀ ∈ Q \ (t₃ ∪ {r₁, r₂, a₀, p₀, q₀})
  obtain ⟨r₁, hr1Q, hr1_f⟩ := hex_pt (insert q₁ (t₃ ∪ t₁)) (by
    have := hcap_ins q₁ (t₃ ∪ t₁); have := hcap_un t₃ t₁; omega)
  obtain ⟨r₂, hr2Q, hr2_f⟩ := hex_pt (insert p₂ (insert r₁ (t₃ ∪ t₂))) (by
    have := hcap_ins p₂ (insert r₁ (t₃ ∪ t₂)); have := hcap_ins r₁ (t₃ ∪ t₂)
    have := hcap_un t₃ t₂; omega)
  obtain ⟨r₀, hr0Q, hr0_f⟩ := hex_pt (insert q₀ (insert p₀ (insert a₀ (insert r₂ (insert r₁ t₃))))) (by
    have := hcap_ins q₀ (insert p₀ (insert a₀ (insert r₂ (insert r₁ t₃))))
    have := hcap_ins p₀ (insert a₀ (insert r₂ (insert r₁ t₃)))
    have := hcap_ins a₀ (insert r₂ (insert r₁ t₃))
    have := hcap_ins r₂ (insert r₁ t₃); have := hcap_ins r₁ t₃; omega)
  simp only [mem_insert, mem_union, not_or] at hp2_f hp3_f hp0_f hq1_f hq3_f hq0_f hr1_f hr2_f hr0_f
  have hQ_ne_v0 : ∀ q ∈ Q, q ≠ v₀ := fun q hq => (mem_erase.mp (mem_sdiff.mp hq).1).1
  have hQ_ne_u1 : ∀ q ∈ Q, q ≠ u₁ := fun q hq h => (mem_sdiff.mp hq).2 (by simp [t₀, h])
  have hQ_ne_u2 : ∀ q ∈ Q, q ≠ u₂ := fun q hq h => (mem_sdiff.mp hq).2 (by simp [t₀, h])
  have hQ_ne_u3 : ∀ q ∈ Q, q ≠ u₃ := fun q hq h => (mem_sdiff.mp hq).2 (by simp [t₀, h])
  -- Coloring c : TSet L → Fin 7
  let c : ↑(TSet L) → Fin 7 := fun A =>
    if A.1 = t₀ ∨ A.1 ∈ P 0 then 0
    else if A.1 ∈ P 1 then 1
    else if A.1 ∈ P 2 then 2
    else if A.1 ∈ P 3 then 3
    else if A.1 = t₁ then 4
    else if A.1 = t₂ then 5
    else 6
  have hc_mem : ∀ A : ↑(TSet L),
      (c A = 0 → A.1 = t₀ ∨ A.1 ∈ P 0) ∧
      (c A = 1 → A.1 ∈ P 1) ∧
      (c A = 2 → A.1 ∈ P 2) ∧
      (c A = 3 → A.1 ∈ P 3) ∧
      (c A = 4 → A.1 = t₁) ∧
      (c A = 5 → A.1 = t₂) ∧
      (c A = 6 → A.1 = t₃) := by
    intro A
    have hA : A.1 = t₀ ∨ A.1 = t₁ ∨ A.1 = t₂ ∨ A.1 = t₃ ∨ A.1 ∈ TQ := by
      have hm : A.1 ∈ insert t₀ (insert t₁ (insert t₂ (insert t₃ TQ))) := hT_eq ▸ A.2
      simpa only [mem_insert, mem_singleton] using hm
    have hA_P : A.1 ∈ TQ → A.1 ∈ P 0 ∨ A.1 ∈ P 1 ∨ A.1 ∈ P 2 ∨ A.1 ∈ P 3 := by
      intro hQ
      have hQ' : A.1 ∈ (univ : Finset (Fin 4)).biUnion P := hPbi.symm ▸ hQ
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hQ'
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr hi))
    simp only [c]
    by_cases h0 : A.1 = t₀ ∨ A.1 ∈ P 0
    · rw [if_pos h0]; exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    rw [if_neg h0]
    by_cases h1 : A.1 ∈ P 1
    · rw [if_pos h1]; exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    rw [if_neg h1]
    by_cases h2 : A.1 ∈ P 2
    · rw [if_pos h2]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    rw [if_neg h2]
    by_cases h3 : A.1 ∈ P 3
    · rw [if_pos h3]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h3, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    rw [if_neg h3]
    by_cases h4 : A.1 = t₁
    · rw [if_pos h4]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h4, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    rw [if_neg h4]
    by_cases h5 : A.1 = t₂
    · rw [if_pos h5]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h5, fun h => absurd h (by decide)⟩
    rw [if_neg h5]
    refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
    rcases hA with h | h | h | h | hQ
    · exact absurd (Or.inl h) h0
    · exact absurd h h4
    · exact absurd h h5
    · exact h
    · rcases hA_P hQ with hp0 | hp1 | hp2 | hp3
      · exact absurd (Or.inr hp0) h0
      · exact absurd hp1 h1
      · exact absurd hp2 h2
      · exact absurd hp3 h3
  have hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
    intro A B hAB ⟨x, hx⟩ hc
    have hAB' : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    have hdisj : Disjoint A.1 B.1 → False := fun hd =>
      disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
    have hA := hc_mem A; have hB := hc_mem B
    generalize hci : c A = ci
    fin_cases ci
    · have hB0 := hB.1 (hc.symm.trans hci)
      rcases hA.1 hci with hAeq | hA0 <;> rcases hB0 with hBeq | hB0'
      · exact hAB' (hAeq.trans hBeq.symm)
      · rw [hAeq] at hdisj
        exact hdisj (disjoint_left.mpr fun z hzt0 hzB => (mem_sdiff.mp (hTQ_inQ _ (hPsub 0 hB0') hzB)).2 hzt0)
      · rw [hBeq] at hdisj
        exact hdisj (disjoint_left.mpr fun z hzA hzt0 => (mem_sdiff.mp (hTQ_inQ _ (hPsub 0 hA0) hzA)).2 hzt0)
      · exact hdisj (hPdisj 0 _ hA0 _ hB0' hAB')
    · exact hdisj (hPdisj 1 _ (hA.2.1 hci) _ (hB.2.1 (hc.symm.trans hci)) hAB')
    · exact hdisj (hPdisj 2 _ (hA.2.2.1 hci) _ (hB.2.2.1 (hc.symm.trans hci)) hAB')
    · exact hdisj (hPdisj 3 _ (hA.2.2.2.1 hci) _ (hB.2.2.2.1 (hc.symm.trans hci)) hAB')
    · exact hAB' ((hA.2.2.2.2.1 hci).trans (hB.2.2.2.2.1 (hc.symm.trans hci)).symm)
    · exact hAB' ((hA.2.2.2.2.2.1 hci).trans (hB.2.2.2.2.2.1 (hc.symm.trans hci)).symm)
    · exact hAB' ((hA.2.2.2.2.2.2 hci).trans (hB.2.2.2.2.2.2 (hc.symm.trans hci)).symm)
  -- Absorbed edges N : Fin 7 → Space
  let N : Fin 7 → Space := fun i =>
    match i with
    | ⟨0, _⟩ => {{v₀, a₀}}
    | ⟨1, _⟩ => {{v₀, u₁}}
    | ⟨2, _⟩ => {{v₀, u₂}}
    | ⟨3, _⟩ => {{v₀, u₃}}
    | ⟨4, _⟩ => {{u₂, p₂}, {u₃, p₃}, {v₀, p₀}}
    | ⟨5, _⟩ => {{u₁, q₁}, {u₃, q₃}, {v₀, q₀}}
    | ⟨6, _⟩ => {{u₁, r₁}, {u₂, r₂}, {v₀, r₀}}
  have hN_sub : ∀ i, N i ⊆ PSet L := by
    intro i e he
    fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
    · rw [he]; exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 a₀ ha₀Q)
    · rw [he]; exact cone_pair_mem hsize hlin hcov hd0 hv01
    · rw [he]; exact cone_pair_mem hsize hlin hcov hd0 hv02
    · rw [he]; exact cone_pair_mem hsize hlin hcov hd0 hv03
    · rcases he with rfl | rfl | rfl
      · exact hpair_u u₂ (by simp [t₀]) hd2 t₂ ht2T ht20 hu2t2 p₂ hp2Q hp2_f.2
      · exact hpair_u u₃ (by simp [t₀]) hd3 t₃ ht3T ht30 hu3t3 p₃ hp3Q hp3_f.2.2
      · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 p₀ hp0Q)
    · rcases he with rfl | rfl | rfl
      · exact hpair_u u₁ (by simp [t₀]) hd1 t₁ ht1T ht10 hu1t1 q₁ hq1Q hq1_f.2
      · exact hpair_u u₃ (by simp [t₀]) hd3 t₃ ht3T ht30 hu3t3 q₃ hq3Q hq3_f.2.2.2
      · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 q₀ hq0Q)
    · rcases he with rfl | rfl | rfl
      · exact hpair_u u₁ (by simp [t₀]) hd1 t₁ ht1T ht10 hu1t1 r₁ hr1Q hr1_f.2.2
      · exact hpair_u u₂ (by simp [t₀]) hd2 t₂ ht2T ht20 hu2t2 r₂ hr2Q hr2_f.2.2.2
      · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 r₀ hr0Q)
  have hN_match : ∀ i, ∀ e1 ∈ N i, ∀ e2 ∈ N i, e1 ≠ e2 → Disjoint e1 e2 := by
    intro i e1 he1 e2 he2 hne
    fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he1 he2
    · exact absurd (he1.trans he2.symm) hne
    · exact absurd (he1.trans he2.symm) hne
    · exact absurd (he1.trans he2.symm) hne
    · exact absurd (he1.trans he2.symm) hne
    · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
      all_goals try exact absurd rfl hne
      · exact disjoint_pair_of_ne h23 (hQ_ne_u2 p₃ hp3Q).symm (hQ_ne_u3 p₂ hp2Q) (Ne.symm hp3_f.1)
      · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 p₀ hp0Q).symm (hQ_ne_v0 p₂ hp2Q) (Ne.symm hp0_f.2.2.1)
      · exact (disjoint_pair_of_ne h23 (hQ_ne_u2 p₃ hp3Q).symm (hQ_ne_u3 p₂ hp2Q) (Ne.symm hp3_f.1)).symm
      · exact disjoint_pair_of_ne hv03 (hQ_ne_u3 p₀ hp0Q).symm (hQ_ne_v0 p₃ hp3Q) (Ne.symm hp0_f.2.1)
      · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 p₀ hp0Q).symm (hQ_ne_v0 p₂ hp2Q) (Ne.symm hp0_f.2.2.1)).symm
      · exact (disjoint_pair_of_ne hv03 (hQ_ne_u3 p₀ hp0Q).symm (hQ_ne_v0 p₃ hp3Q) (Ne.symm hp0_f.2.1)).symm
    · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
      all_goals try exact absurd rfl hne
      · exact disjoint_pair_of_ne h13 (hQ_ne_u1 q₃ hq3Q).symm (hQ_ne_u3 q₁ hq1Q) (Ne.symm hq3_f.2.1)
      · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 q₀ hq0Q).symm (hQ_ne_v0 q₁ hq1Q) (Ne.symm hq0_f.2.2.2.1)
      · exact (disjoint_pair_of_ne h13 (hQ_ne_u1 q₃ hq3Q).symm (hQ_ne_u3 q₁ hq1Q) (Ne.symm hq3_f.2.1)).symm
      · exact disjoint_pair_of_ne hv03 (hQ_ne_u3 q₀ hq0Q).symm (hQ_ne_v0 q₃ hq3Q) (Ne.symm hq0_f.2.2.1)
      · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 q₀ hq0Q).symm (hQ_ne_v0 q₁ hq1Q) (Ne.symm hq0_f.2.2.2.1)).symm
      · exact (disjoint_pair_of_ne hv03 (hQ_ne_u3 q₀ hq0Q).symm (hQ_ne_v0 q₃ hq3Q) (Ne.symm hq0_f.2.2.1)).symm
    · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
      all_goals try exact absurd rfl hne
      · exact disjoint_pair_of_ne h12 (hQ_ne_u1 r₂ hr2Q).symm (hQ_ne_u2 r₁ hr1Q) (Ne.symm hr2_f.2.1)
      · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 r₀ hr0Q).symm (hQ_ne_v0 r₁ hr1Q) (Ne.symm hr0_f.2.2.2.2.1)
      · exact (disjoint_pair_of_ne h12 (hQ_ne_u1 r₂ hr2Q).symm (hQ_ne_u2 r₁ hr1Q) (Ne.symm hr2_f.2.1)).symm
      · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 r₀ hr0Q).symm (hQ_ne_v0 r₂ hr2Q) (Ne.symm hr0_f.2.2.2.1)
      · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 r₀ hr0Q).symm (hQ_ne_v0 r₁ hr1Q) (Ne.symm hr0_f.2.2.2.2.1)).symm
      · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 r₀ hr0Q).symm (hQ_ne_v0 r₂ hr2Q) (Ne.symm hr0_f.2.2.2.1)).symm
  have hN_avoid : ∀ A : ↑(TSet L), ∀ e ∈ N (c A), Disjoint A.1 e := by
    intro A e he
    have hv0A : v₀ ∉ A.1 := fun h => by
      have := hv₀ A.1 (mem_filter.mp A.2).1 h; have := triple_card_eq3 hmax A.2; omega
    have hA := hc_mem A
    generalize hci : c A = ci
    fin_cases ci <;> rw [hci] at he <;> simp only [N, mem_insert, mem_singleton] at he
    · rw [he, disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv0A
      · rcases hA.1 hci with h0 | hP0
        · rw [h0]; exact (mem_sdiff.mp ha₀Q).2
        · exact fun h => ha₀P0 (mem_biUnion.mpr ⟨A.1, hP0, h⟩)
    · rw [he, disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv0A
      · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 1 (hA.2.1 hci)) h)).2 (by simp [t₀])
    · rw [he, disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv0A
      · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 2 (hA.2.2.1 hci)) h)).2 (by simp [t₀])
    · rw [he, disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv0A
      · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 3 (hA.2.2.2.1 hci)) h)).2 (by simp [t₀])
    · have hA1 := hA.2.2.2.2.1 hci; rw [hA1]
      rcases he with rfl | rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
        simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
      · exact ht1_not_u2
      · exact hp2_f.1
      · exact ht1_not_u3
      · exact hp3_f.2.1
      · exact hA1 ▸ hv0A
      · exact hp0_f.2.2.2
    · have hA2 := hA.2.2.2.2.2.1 hci; rw [hA2]
      rcases he with rfl | rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
        simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
      · exact ht2_not_u1
      · exact hq1_f.1
      · exact ht2_not_u3
      · exact hq3_f.2.2.1
      · exact hA2 ▸ hv0A
      · exact hq0_f.2.2.2.2
    · have hA3 := hA.2.2.2.2.2.2 hci; rw [hA3]
      rcases he with rfl | rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
        simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
      · exact ht3_not_u1
      · exact hr1_f.2.1
      · exact ht3_not_u2
      · exact hr2_f.2.2.1
      · exact hA3 ▸ hv0A
      · exact hr0_f.2.2.2.2.2
  have hN_unique : ∀ i j : Fin 7, i ≠ j → Disjoint (N i) (N j) := by
    let owner (e : Block) : Fin 7 :=
      if v₀ ∈ e then
        if a₀ ∈ e then 0 else if u₁ ∈ e then 1 else if u₂ ∈ e then 2 else
        if u₃ ∈ e then 3 else if p₀ ∈ e then 4 else if q₀ ∈ e then 5 else 6
      else if u₁ ∈ e then
        if q₁ ∈ e then 5 else 6
      else if u₂ ∈ e then
        if p₂ ∈ e then 4 else 6
      else
        if p₃ ∈ e then 4 else 5
    have hmp (x y z : Point) : z ∈ ({x, y} : Block) ↔ z = x ∨ z = y := by simp
    have hown : ∀ i : Fin 7, ∀ e ∈ N i, owner e = i := by
      intro i e he
      fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
      · rw [he]; simp only [owner, hmp, true_or, or_true, ↓reduceIte]; rfl
      · rw [he]; simp only [owner, hmp, true_or, or_true, ↓reduceIte]
        rw [if_neg (by rintro (h | h); exact hQ_ne_v0 a₀ ha₀Q h; exact hQ_ne_u1 a₀ ha₀Q h)]; rfl
      · rw [he]; simp only [owner, hmp, true_or, or_true, ↓reduceIte]
        rw [if_neg (by rintro (h | h); exact hQ_ne_v0 a₀ ha₀Q h; exact hQ_ne_u2 a₀ ha₀Q h),
          if_neg (by rintro (h | h); exact hv01 h; exact h12 h)]; rfl
      · rw [he]; simp only [owner, hmp, true_or, or_true, ↓reduceIte]
        rw [if_neg (by rintro (h | h); exact hQ_ne_v0 a₀ ha₀Q h; exact hQ_ne_u3 a₀ ha₀Q h),
          if_neg (by rintro (h | h); exact hv01 h; exact h13 h),
          if_neg (by rintro (h | h); exact hv02 h; exact h23 h)]; rfl
      · rcases he with rfl | rfl | rfl
        · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 p₂ hp2Q h.symm),
            if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 p₂ hp2Q h.symm)]; rfl
        · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hv03 h.symm; exact hQ_ne_v0 p₃ hp3Q h.symm),
            if_neg (by rintro (h | h); exact h13 h; exact hQ_ne_u1 p₃ hp3Q h.symm),
            if_neg (by rintro (h | h); exact h23 h; exact hQ_ne_u2 p₃ hp3Q h.symm)]; rfl
        · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hQ_ne_v0 a₀ ha₀Q h; exact hp0_f.1 h.symm),
            if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 p₀ hp0Q h.symm),
            if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 p₀ hp0Q h.symm),
            if_neg (by rintro (h | h); exact hv03 h; exact hQ_ne_u3 p₀ hp0Q h.symm)]; rfl
      · rcases he with rfl | rfl | rfl
        · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 q₁ hq1Q h.symm)]; rfl
        · simp only [owner, hmp, true_or, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hv03 h.symm; exact hQ_ne_v0 q₃ hq3Q h.symm),
            if_neg (by rintro (h | h); exact h13 h; exact hQ_ne_u1 q₃ hq3Q h.symm),
            if_neg (by rintro (h | h); exact h23 h; exact hQ_ne_u2 q₃ hq3Q h.symm),
            if_neg (by rintro (h | h); exact hQ_ne_u3 p₃ hp3Q h; exact hq3_f.1 h.symm)]; rfl
        · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hQ_ne_v0 a₀ ha₀Q h; exact hq0_f.2.1 h.symm),
            if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 q₀ hq0Q h.symm),
            if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 q₀ hq0Q h.symm),
            if_neg (by rintro (h | h); exact hv03 h; exact hQ_ne_u3 q₀ hq0Q h.symm),
            if_neg (by rintro (h | h); exact hQ_ne_v0 p₀ hp0Q h; exact hq0_f.1 h.symm)]; rfl
      · rcases he with rfl | rfl | rfl
        · simp only [owner, hmp, true_or, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 r₁ hr1Q h.symm),
            if_neg (by rintro (h | h); exact hQ_ne_u1 q₁ hq1Q h; exact hr1_f.1 h.symm)]; rfl
        · simp only [owner, hmp, true_or, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 r₂ hr2Q h.symm),
            if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 r₂ hr2Q h.symm),
            if_neg (by rintro (h | h); exact hQ_ne_u2 p₂ hp2Q h; exact hr2_f.1 h.symm)]; rfl
        · simp only [owner, hmp, true_or, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hQ_ne_v0 a₀ ha₀Q h; exact hr0_f.2.2.1 h.symm),
            if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 r₀ hr0Q h.symm),
            if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 r₀ hr0Q h.symm),
            if_neg (by rintro (h | h); exact hv03 h; exact hQ_ne_u3 r₀ hr0Q h.symm),
            if_neg (by rintro (h | h); exact hQ_ne_v0 p₀ hp0Q h; exact hr0_f.2.1 h.symm),
            if_neg (by rintro (h | h); exact hQ_ne_v0 q₀ hq0Q h; exact hr0_f.1 h.symm)]; rfl
    intro i j hij; rw [disjoint_left]; intro e hei hej
    exact hij ((hown i e hei).symm.trans (hown j e hej))
  -- Degrees: ≤ 4 on {v₀, u₁, u₂, u₃}, ≤ 5 on Q
  have hdeg_nonQ : ∀ v, v ∉ Q → deg (PSet L \ Absorbed N) v ≤ 4 := by
    intro v hv
    have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
    by_cases hv0 : v = v₀
    · subst v
      let S7 : Space := {({v₀, a₀} : Block), ({v₀, u₁} : Block), ({v₀, u₂} : Block), ({v₀, u₃} : Block), ({v₀, p₀} : Block), ({v₀, q₀} : Block), ({v₀, r₀} : Block)}
      have h7 : S7.card = 7 := by
        have pne := fun {x y : Point} (hx : x ≠ v₀) (hy : y ≠ v₀) (hxy : x ≠ y) =>
          pair_ne_of_left_eq hx hy hxy
        rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_v0 a₀ ha₀Q) hv01 (hQ_ne_u1 a₀ ha₀Q), pne (hQ_ne_v0 a₀ ha₀Q) hv02 (hQ_ne_u2 a₀ ha₀Q), pne (hQ_ne_v0 a₀ ha₀Q) hv03 (hQ_ne_u3 a₀ ha₀Q), pne (hQ_ne_v0 a₀ ha₀Q) (hQ_ne_v0 p₀ hp0Q) (Ne.symm hp0_f.1), pne (hQ_ne_v0 a₀ ha₀Q) (hQ_ne_v0 q₀ hq0Q) (Ne.symm hq0_f.2.1), pne (hQ_ne_v0 a₀ ha₀Q) (hQ_ne_v0 r₀ hr0Q) (Ne.symm hr0_f.2.2.1)⟩),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv01 hv02 h12, pne hv01 hv03 h13, pne hv01 (hQ_ne_v0 p₀ hp0Q) (hQ_ne_u1 p₀ hp0Q).symm, pne hv01 (hQ_ne_v0 q₀ hq0Q) (hQ_ne_u1 q₀ hq0Q).symm, pne hv01 (hQ_ne_v0 r₀ hr0Q) (hQ_ne_u1 r₀ hr0Q).symm⟩),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv02 hv03 h23, pne hv02 (hQ_ne_v0 p₀ hp0Q) (hQ_ne_u2 p₀ hp0Q).symm, pne hv02 (hQ_ne_v0 q₀ hq0Q) (hQ_ne_u2 q₀ hq0Q).symm, pne hv02 (hQ_ne_v0 r₀ hr0Q) (hQ_ne_u2 r₀ hr0Q).symm⟩),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv03 (hQ_ne_v0 p₀ hp0Q) (hQ_ne_u3 p₀ hp0Q).symm, pne hv03 (hQ_ne_v0 q₀ hq0Q) (hQ_ne_u3 q₀ hq0Q).symm, pne hv03 (hQ_ne_v0 r₀ hr0Q) (hQ_ne_u3 r₀ hr0Q).symm⟩),
          card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_v0 p₀ hp0Q) (hQ_ne_v0 q₀ hq0Q) (Ne.symm hq0_f.1), pne (hQ_ne_v0 p₀ hp0Q) (hQ_ne_v0 r₀ hr0Q) (Ne.symm hr0_f.2.1)⟩),
          card_insert_of_notMem (by simp only [mem_singleton]; exact pne (hQ_ne_v0 q₀ hq0Q) (hQ_ne_v0 r₀ hr0Q) (Ne.symm hr0_f.1)),
          card_singleton]
      have hle := deg_sdiff_ge_of_edges hN_sub v₀ (E' := S7)
        (by intro e he; simp only [S7, mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
            · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
            · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
            · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
            · exact mem_biUnion.mpr ⟨4, mem_univ _, by simp [N]⟩
            · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
            · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
        (by intro e he; simp only [S7, mem_insert, mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      rw [h7] at hle; omega
    · have hvt0 : v ∈ t₀ := by
        by_contra h; exact hv (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ v⟩, h⟩)
      simp only [t₀, mem_insert, mem_singleton] at hvt0
      rcases hvt0 with h | h | h
      · subst v; let S3 : Space := {({v₀, u₁} : Block), ({u₁, q₁} : Block), ({u₁, r₁} : Block)}
        have h3 : S3.card = 3 := by
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨pair_ne_of_disj_pt hv01.symm (hQ_ne_v0 q₁ hq1Q).symm, pair_ne_of_disj_pt hv01.symm (hQ_ne_v0 r₁ hr1Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_singleton]; exact pair_ne_of_left_eq (hQ_ne_u1 q₁ hq1Q) (hQ_ne_u1 r₁ hr1Q) (Ne.symm hr1_f.1)),
            card_singleton]
        have hle := deg_sdiff_ge_of_edges hN_sub u₁ (E' := S3)
          (by intro e he; simp only [S3, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl
              · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
          (by intro e he; simp only [S3, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl <;> simp)
        rw [h3] at hle; omega
      · subst v; let S3 : Space := {({v₀, u₂} : Block), ({u₂, p₂} : Block), ({u₂, r₂} : Block)}
        have h3 : S3.card = 3 := by
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨pair_ne_of_disj_pt hv02.symm (hQ_ne_v0 p₂ hp2Q).symm, pair_ne_of_disj_pt hv02.symm (hQ_ne_v0 r₂ hr2Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_singleton]; exact pair_ne_of_left_eq (hQ_ne_u2 p₂ hp2Q) (hQ_ne_u2 r₂ hr2Q) (Ne.symm hr2_f.1)),
            card_singleton]
        have hle := deg_sdiff_ge_of_edges hN_sub u₂ (E' := S3)
          (by intro e he; simp only [S3, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl
              · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨4, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
          (by intro e he; simp only [S3, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl <;> simp)
        rw [h3] at hle; omega
      · subst v; let S3 : Space := {({v₀, u₃} : Block), ({u₃, p₃} : Block), ({u₃, q₃} : Block)}
        have h3 : S3.card = 3 := by
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨pair_ne_of_disj_pt hv03.symm (hQ_ne_v0 p₃ hp3Q).symm, pair_ne_of_disj_pt hv03.symm (hQ_ne_v0 q₃ hq3Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_singleton]; exact pair_ne_of_left_eq (hQ_ne_u3 p₃ hp3Q) (hQ_ne_u3 q₃ hq3Q) (Ne.symm hq3_f.1)),
            card_singleton]
        have hle := deg_sdiff_ge_of_edges hN_sub u₃ (E' := S3)
          (by intro e he; simp only [S3, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl
              · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨4, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩)
          (by intro e he; simp only [S3, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl <;> simp)
        rw [h3] at hle; omega
  have hdeg_le5 : ∀ v, deg (PSet L \ Absorbed N) v ≤ 5 := by
    intro v
    by_cases hvQ : v ∈ Q
    · have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
      have h3 : 3 ≤ deg (TSet L) v := (hdegQ v hvQ).symm.le.trans (card_le_card (filter_subset_filter _ hTQ_sub))
      have hle : deg (PSet L \ Absorbed N) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
      omega
    · exact (hdeg_nonQ v hvQ).trans (by decide)
  exact color_of_simple_seed hsize (by decide) hc_prop
    (Compatible.mk hN_sub hN_match hN_avoid hN_unique) hdeg_le5
    (fun B hB hne => forest_of_eight_on_eight_sub hlin hmax hTQ_sub sdiff_subset hQ8 hTQ_inQ hdegQ
      (fun x hx => by
        by_contra hnotQ
        have hx5 : deg (PSet L \ Absorbed N) x = 5 := (mem_filter.mp (hB hx)).2
        have := hdeg_nonQ x hnotQ; omega) hne)

set_option maxHeartbeats 800000 in
/-- Solver for `m = 12`, `R = {u₁, u₂, u₃}` with degrees `(1, 1, 2)` and `8` triples inside `Q = V11 \ R`. -/
private lemma solve_n3_eq_8_112 {L : Space} {v₀ u₁ u₂ u₃ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hm12 : (TSet L).card = 12)
    (hu1 : u₁ ∈ V11 v₀) (hu2 : u₂ ∈ V11 v₀) (hu3 : u₃ ∈ V11 v₀)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hd1 : deg (TSet L) u₁ = 1) (hd2 : deg (TSet L) u₂ = 1) (hd3 : deg (TSet L) u₃ = 2)
    (hTQ : ((TSet L).filter fun t => t ⊆ V11 v₀ \ {u₁, u₂, u₃}).card = 8) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let R : Block := {u₁, u₂, u₃}
  let Q : Block := V11 v₀ \ R
  let TQ : Space := (TSet L).filter fun t => t ⊆ Q
  have hv01 : u₁ ≠ v₀ := (mem_erase.mp hu1).1
  have hv02 : u₂ ≠ v₀ := (mem_erase.mp hu2).1
  have hv03 : u₃ ≠ v₀ := (mem_erase.mp hu3).1
  have hd0 : deg (TSet L) v₀ = 0 := by
    rw [deg, card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  have hR_sub : R ⊆ V11 v₀ := by
    intro x hx; simp only [R, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hR_card : R.card = 3 := by
    rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  have hQ8 : Q.card = 8 := by
    rw [card_sdiff_of_subset hR_sub]; dsimp only [V11]
    rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin, hR_card]
  have hTQ_sub : TQ ⊆ TSet L := filter_subset _ _
  have hTQ_3 : ∀ a ∈ TQ, a.card = 3 := fun a ha => triple_card_eq3 hmax (hTQ_sub ha)
  have hTQ_lin : Linear TQ := fun a ha b hb =>
    hlin a (mem_filter.mp (hTQ_sub ha)).1 b (mem_filter.mp (hTQ_sub hb)).1
  have hTQ_inQ : ∀ a ∈ TQ, a ⊆ Q := fun a ha => (mem_filter.mp ha).2
  obtain ⟨hdegQ, P, hPsub, hPcard, hPdisj, hPpair, hPbi⟩ :=
    eight_on_eight_four_classes hTQ hQ8 hTQ_3 hTQ_lin hTQ_inQ
  -- Every triple in T \ TQ meets R in exactly 1 point
  let Trest : Space := TSet L \ TQ
  have hTrest_card : Trest.card = 4 := by
    rw [card_sdiff_of_subset hTQ_sub, hm12, hTQ]
  have hTrest_ge1 : ∀ t ∈ Trest, 1 ≤ (t ∩ R).card := by
    intro t ht
    obtain ⟨htT, htnotQ⟩ := mem_sdiff.mp ht
    have hnotSub : ¬ t ⊆ Q := fun h => htnotQ (mem_filter.mpr ⟨htT, h⟩)
    rw [not_subset] at hnotSub; obtain ⟨x, hxt, hxnotQ⟩ := hnotSub
    have hxv0 : x ≠ v₀ := fun h => by
      subst h; have := hv₀ t (mem_filter.mp htT).1 hxt; have := triple_card_eq3 hmax htT; omega
    have hxR : x ∈ R := by
      by_contra h; exact hxnotQ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv0, mem_univ x⟩, h⟩)
    exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hxt, hxR⟩⟩
  have hsum_inter : ∑ t ∈ Trest, (t ∩ R).card = 4 := by
    have h1 : ∑ t ∈ Trest, (t ∩ R).card = ∑ u ∈ R, deg (TSet L) u := by
      have hint : ∀ t : Block, (t ∩ R).card = ∑ u ∈ R, (if u ∈ t then 1 else 0) := by
        intro t; rw [← card_filter, filter_mem_eq_inter, inter_comm]
      simp_rw [hint, deg, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun u hu => ?_
      have hzero : ∑ t ∈ TQ, (if u ∈ t then 1 else 0) = 0 := by
        refine sum_eq_zero fun t ht => if_neg (fun hut => (mem_sdiff.mp (hTQ_inQ t ht hut)).2 hu)
      have hsp := sum_sdiff hTQ_sub (f := fun t => if u ∈ t then 1 else 0)
      change ∑ t ∈ Trest, (if u ∈ t then 1 else 0) + ∑ t ∈ TQ, (if u ∈ t then 1 else 0) = _ at hsp
      rw [hzero, Nat.add_zero] at hsp; exact hsp
    rw [h1]; dsimp only [R]; rw [sum_insert (by simp [h12, h13]), sum_pair h23, hd1, hd2, hd3]
    rfl
  have hTrest_eq1 : ∀ t ∈ Trest, (t ∩ R).card = 1 := by
    intro t ht
    by_contra hne1
    have hge2 : 2 ≤ (t ∩ R).card := by have := hTrest_ge1 t ht; omega
    have hsum_gt : 4 < ∑ s ∈ Trest, (s ∩ R).card := by
      have hsplit := add_sum_erase Trest (fun s => (s ∩ R).card) ht
      have her : (Trest.erase t).card ≤ ∑ s ∈ Trest.erase t, (s ∩ R).card := by
        calc (Trest.erase t).card = ∑ _s ∈ Trest.erase t, 1 := by simp
          _ ≤ ∑ s ∈ Trest.erase t, (s ∩ R).card := sum_le_sum fun s hs => hTrest_ge1 s (mem_of_mem_erase hs)
      rw [card_erase_of_mem ht, hTrest_card] at her; omega
    omega
  -- Extract unique t₁, t₂ and two triples t₃, t₄
  obtain ⟨t₁, ht1_eq⟩ := card_eq_one.mp hd1
  have ht1_mem : t₁ ∈ (TSet L).filter fun t => u₁ ∈ t := by rw [ht1_eq]; exact mem_singleton_self _
  obtain ⟨ht1T, hu1t1⟩ := mem_filter.mp ht1_mem
  obtain ⟨t₂, ht2_eq⟩ := card_eq_one.mp hd2
  have ht2_mem : t₂ ∈ (TSet L).filter fun t => u₂ ∈ t := by rw [ht2_eq]; exact mem_singleton_self _
  obtain ⟨ht2T, hu2t2⟩ := mem_filter.mp ht2_mem
  obtain ⟨t₃, t₄, ht34, ht34_eq⟩ := card_eq_two.mp hd3
  have ht3_mem : t₃ ∈ (TSet L).filter fun t => u₃ ∈ t := by rw [ht34_eq]; simp
  have ht4_mem : t₄ ∈ (TSet L).filter fun t => u₃ ∈ t := by rw [ht34_eq]; simp
  obtain ⟨ht3T, hu3t3⟩ := mem_filter.mp ht3_mem
  obtain ⟨ht4T, hu3t4⟩ := mem_filter.mp ht4_mem
  have hmem_Trest : ∀ t ∈ TSet L, ∀ u ∈ R, u ∈ t → t ∈ Trest := fun t ht u hu hut =>
    mem_sdiff.mpr ⟨ht, fun hQ => (mem_sdiff.mp (hTQ_inQ t hQ hut)).2 hu⟩
  have honly_u : ∀ t ∈ Trest, ∀ u ∈ R, u ∈ t → ∀ x ∈ R, x ∈ t → x = u := by
    intro t ht u hu hut x hx hxt
    have h1 : (t ∩ R).card = 1 := hTrest_eq1 t ht
    obtain ⟨w, hw⟩ := card_eq_one.mp h1
    have huw : u = w := mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hut, hu⟩)
    have hxw : x = w := mem_singleton.mp (hw ▸ mem_inter.mpr ⟨hxt, hx⟩)
    exact hxw.trans huw.symm
  have ht1R := hmem_Trest t₁ ht1T u₁ (by simp [R]) hu1t1
  have ht2R := hmem_Trest t₂ ht2T u₂ (by simp [R]) hu2t2
  have ht3R := hmem_Trest t₃ ht3T u₃ (by simp [R]) hu3t3
  have ht4R := hmem_Trest t₄ ht4T u₃ (by simp [R]) hu3t4
  have hu2_nt1 : u₂ ∉ t₁ := fun h => h12.symm (honly_u t₁ ht1R u₁ (by simp [R]) hu1t1 u₂ (by simp [R]) h)
  have hu3_nt1 : u₃ ∉ t₁ := fun h => h13.symm (honly_u t₁ ht1R u₁ (by simp [R]) hu1t1 u₃ (by simp [R]) h)
  have hu1_nt2 : u₁ ∉ t₂ := fun h => h12 (honly_u t₂ ht2R u₂ (by simp [R]) hu2t2 u₁ (by simp [R]) h)
  have hu3_nt2 : u₃ ∉ t₂ := fun h => h23.symm (honly_u t₂ ht2R u₂ (by simp [R]) hu2t2 u₃ (by simp [R]) h)
  have hu1_nt3 : u₁ ∉ t₃ := fun h => h13 (honly_u t₃ ht3R u₃ (by simp [R]) hu3t3 u₁ (by simp [R]) h)
  have hu2_nt3 : u₂ ∉ t₃ := fun h => h23 (honly_u t₃ ht3R u₃ (by simp [R]) hu3t3 u₂ (by simp [R]) h)
  have hu1_nt4 : u₁ ∉ t₄ := fun h => h13 (honly_u t₄ ht4R u₃ (by simp [R]) hu3t4 u₁ (by simp [R]) h)
  have hu2_nt4 : u₂ ∉ t₄ := fun h => h23 (honly_u t₄ ht4R u₃ (by simp [R]) hu3t4 u₂ (by simp [R]) h)
  have ht12 : t₁ ≠ t₂ := fun h => hu2_nt1 (h ▸ hu2t2)
  have ht13 : t₁ ≠ t₃ := fun h => hu3_nt1 (h ▸ hu3t3)
  have ht14 : t₁ ≠ t₄ := fun h => hu3_nt1 (h ▸ hu3t4)
  have ht23 : t₂ ≠ t₃ := fun h => hu3_nt2 (h ▸ hu3t3)
  have ht24 : t₂ ≠ t₄ := fun h => hu3_nt2 (h ▸ hu3t4)
  have hTrest_eq : Trest = {t₁, t₂, t₃, t₄} := by
    symm; apply eq_of_subset_of_card_le
    · intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem (by simp [ht12, ht13, ht14]),
        card_insert_of_notMem (by simp [ht23, ht24]), card_pair ht34, hTrest_card]
  -- Pair memberships inside R and from u₁, u₂ to Q
  have hp_u12 : ({u₁, u₂} : Block) ∈ PSet L := by
    refine pair_mem_of_not_in_triple hsize hlin hcov h12 ?_
    intro a ha hsub_a
    have ha1 : a = t₁ := mem_singleton.mp (ht1_eq ▸ mem_filter.mpr ⟨ha, hsub_a (by simp)⟩)
    exact hu2_nt1 (ha1 ▸ hsub_a (by simp))
  have hp_u13 : ({u₁, u₃} : Block) ∈ PSet L := by
    refine pair_mem_of_not_in_triple hsize hlin hcov h13 ?_
    intro a ha hsub_a
    have ha1 : a = t₁ := mem_singleton.mp (ht1_eq ▸ mem_filter.mpr ⟨ha, hsub_a (by simp)⟩)
    exact hu3_nt1 (ha1 ▸ hsub_a (by simp))
  have hp_u23 : ({u₂, u₃} : Block) ∈ PSet L := by
    refine pair_mem_of_not_in_triple hsize hlin hcov h23 ?_
    intro a ha hsub_a
    have ha2 : a = t₂ := mem_singleton.mp (ht2_eq ▸ mem_filter.mpr ⟨ha, hsub_a (by simp)⟩)
    exact hu3_nt2 (ha2 ▸ hsub_a (by simp))
  have hQ_ne_v0 : ∀ q ∈ Q, q ≠ v₀ := fun q hq => (mem_erase.mp (mem_sdiff.mp hq).1).1
  have hQ_ne_u1 : ∀ q ∈ Q, q ≠ u₁ := fun q hq h => (mem_sdiff.mp hq).2 (by simp [R, h])
  have hQ_ne_u2 : ∀ q ∈ Q, q ≠ u₂ := fun q hq h => (mem_sdiff.mp hq).2 (by simp [R, h])
  have hQ_ne_u3 : ∀ q ∈ Q, q ≠ u₃ := fun q hq h => (mem_sdiff.mp hq).2 (by simp [R, h])
  have hp_u1Q : ∀ q ∈ Q, q ∉ t₁ → ({u₁, q} : Block) ∈ PSet L := by
    intro q hq hqt1
    refine pair_mem_of_not_in_triple hsize hlin hcov (hQ_ne_u1 q hq).symm ?_
    intro a ha hsub_a
    exact hqt1 ((mem_singleton.mp (ht1_eq ▸ mem_filter.mpr ⟨ha, hsub_a (by simp)⟩)) ▸ hsub_a (by simp))
  have hp_u2Q : ∀ q ∈ Q, q ∉ t₂ → ({u₂, q} : Block) ∈ PSet L := by
    intro q hq hqt2
    refine pair_mem_of_not_in_triple hsize hlin hcov (hQ_ne_u2 q hq).symm ?_
    intro a ha hsub_a
    exact hqt2 ((mem_singleton.mp (ht2_eq ▸ mem_filter.mpr ⟨ha, hsub_a (by simp)⟩)) ▸ hsub_a (by simp))
  have hcap2 : ∀ t ∈ Trest, (t ∩ Q).card = 2 := by
    intro t ht
    have htT := (mem_sdiff.mp ht).1
    have hsubV : t ⊆ V11 v₀ := fun x hx => mem_erase.mpr ⟨fun h => by
      subst h; have := hv₀ t (mem_filter.mp htT).1 hx; have := triple_card_eq3 hmax htT; omega, mem_univ x⟩
    have hdisj : Disjoint (t ∩ Q) (t ∩ R) := by
      rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp (mem_inter.mp hx1).2).2 (mem_inter.mp hx2).2
    have hun : (t ∩ Q) ∪ (t ∩ R) = t := by
      ext x; simp only [mem_union, mem_inter]
      exact ⟨fun h => h.elim And.left And.left, fun hx =>
        if hxR : x ∈ R then Or.inr ⟨hx, hxR⟩ else Or.inl ⟨hx, mem_sdiff.mpr ⟨hsubV hx, hxR⟩⟩⟩
    have hc := card_union_of_disjoint hdisj
    rw [hun, triple_card_eq3 hmax htT, hTrest_eq1 t ht] at hc; omega
  have ht1_cap := hcap2 t₁ ht1R
  have ht2_cap := hcap2 t₂ ht2R
  have ht3_cap := hcap2 t₃ ht3R
  have ht4_cap := hcap2 t₄ ht4R
  -- Helper to pick points in Q avoiding forbidden sets
  have hex_pt : ∀ (forb : Block), (forb ∩ Q).card < 8 → ∃ x ∈ Q, x ∉ forb := by
    intro forb hlt
    have hpos : 0 < (Q \ (forb ∩ Q)).card := by rw [card_sdiff_of_subset inter_subset_right, hQ8]; omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact ⟨x, (mem_sdiff.mp hx).1, fun hf => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨hf, (mem_sdiff.mp hx).1⟩)⟩
  have hcap_un : ∀ (A B : Block), ((A ∪ B) ∩ Q).card ≤ (A ∩ Q).card + (B ∩ Q).card := by
    intro A B; rw [union_inter_distrib_right]; exact card_union_le _ _
  have hcap_ins : ∀ (x : Point) (A : Block), ((insert x A) ∩ Q).card ≤ (A ∩ Q).card + 1 := by
    intro x A
    calc ((insert x A) ∩ Q).card = (({x} ∪ A) ∩ Q).card := by rw [singleton_union]
      _ ≤ ({x} ∩ Q).card + (A ∩ Q).card := hcap_un _ _
      _ ≤ 1 + (A ∩ Q).card := by gcongr; exact (card_le_card inter_subset_left).trans (by simp)
      _ = (A ∩ Q).card + 1 := Nat.add_comm _ _
  -- Free point a₃ ∈ Q \ (P 3).biUnion id
  have hP3_bi_card : ((P 3).biUnion id).card = 6 := by
    rw [card_biUnion]
    · change ∑ a ∈ P 3, a.card = 6
      rw [sum_congr rfl fun a ha => hTQ_3 a (hPsub 3 ha), sum_const, smul_eq_mul, hPcard 3]
    · intro a ha b hb hab; exact hPdisj 3 a ha b hb hab
  have hP3_bi_sub : (P 3).biUnion id ⊆ Q := fun x hx => by
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx; exact hTQ_inQ a (hPsub 3 ha) hxa
  obtain ⟨a₃, ha₃_mem⟩ := nonempty_of_ne_empty (s := Q \ (P 3).biUnion id) (by
    intro h; have := congrArg card h; rw [card_sdiff_of_subset hP3_bi_sub, hQ8, hP3_bi_card] at this; simp at this)
  have ha₃Q : a₃ ∈ Q := (mem_sdiff.mp ha₃_mem).1
  have ha₃P3 : a₃ ∉ (P 3).biUnion id := (mem_sdiff.mp ha₃_mem).2
  -- Existence of a disjoint pair with t₁: Disjoint t₁ t₂ ∨ Disjoint t₁ t₃ ∨ Disjoint t₁ t₄
  have hdisj_choice : Disjoint t₁ t₂ ∨ Disjoint t₁ t₃ ∨ Disjoint t₁ t₄ := by
    by_cases h12d : Disjoint t₁ t₂
    · exact Or.inl h12d
    · rw [not_disjoint_iff] at h12d; obtain ⟨q, hqt1, hqt2⟩ := h12d
      have hqQ : q ∈ Q := by
        have hqv0 : q ≠ v₀ := fun h => by
          subst h; have := hv₀ t₁ (mem_filter.mp ht1T).1 hqt1; have := triple_card_eq3 hmax ht1T; omega
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hqv0, mem_univ q⟩, ?_⟩
        intro hqR; simp only [R, mem_insert, mem_singleton] at hqR
        rcases hqR with rfl | rfl | rfl
        · exact hu1_nt2 hqt2
        · exact hu2_nt1 hqt1
        · exact hu3_nt1 hqt1
      -- q has deg_TQ q = 3 and q ∈ t₁, t₂, so q ∉ t₃ and q ∉ t₄ (since deg_T q ≤ 5)
      have hq_not_34 : q ∉ t₃ ∧ q ∉ t₄ := by
        have hdeg_le5 : deg (TSet L) q ≤ 5 := by
          have := deg_pair_add_two_triple hsize hlin hcov hmax q; omega
        have hsub5 : insert t₁ (insert t₂ (TQ.filter fun a => q ∈ a)) ⊆ (TSet L).filter fun a => q ∈ a := by
          intro a ha; simp only [mem_insert] at ha
          rcases ha with rfl | rfl | haQ
          · exact mem_filter.mpr ⟨ht1T, hqt1⟩
          · exact mem_filter.mpr ⟨ht2T, hqt2⟩
          · exact mem_filter.mpr ⟨hTQ_sub (mem_filter.mp haQ).1, (mem_filter.mp haQ).2⟩
        have hc5 : (insert t₁ (insert t₂ (TQ.filter fun a => q ∈ a))).card = 5 := by
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_filter, not_or]; exact ⟨ht12, fun h => (mem_sdiff.mp ht1R).2 h.1⟩),
            card_insert_of_notMem (by simp only [mem_filter]; exact fun h => (mem_sdiff.mp ht2R).2 h.1)]
          exact congrArg (· + 2) (hdegQ q hqQ)
        have heq5 : insert t₁ (insert t₂ (TQ.filter fun a => q ∈ a)) = (TSet L).filter fun a => q ∈ a :=
          eq_of_subset_of_card_le hsub5 (by rw [hc5]; exact hdeg_le5)
        constructor
        · intro hqt3
          have hm : t₃ ∈ insert t₁ (insert t₂ (TQ.filter fun a => q ∈ a)) := heq5 ▸ mem_filter.mpr ⟨ht3T, hqt3⟩
          simp only [mem_insert, mem_filter] at hm
          rcases hm with h | h | h
          · exact ht13 h.symm
          · exact ht23 h.symm
          · exact (mem_sdiff.mp ht3R).2 h.1
        · intro hqt4
          have hm : t₄ ∈ insert t₁ (insert t₂ (TQ.filter fun a => q ∈ a)) := heq5 ▸ mem_filter.mpr ⟨ht4T, hqt4⟩
          simp only [mem_insert, mem_filter] at hm
          rcases hm with h | h | h
          · exact ht14 h.symm
          · exact ht24 h.symm
          · exact (mem_sdiff.mp ht4R).2 h.1
      -- t₁ ∩ Q has size 2, containing q; let q' be the other point of t₁ ∩ Q
      have hc1 : ((t₁ ∩ Q).erase q).card = 1 := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨hqt1, hqQ⟩), ht1_cap]
      obtain ⟨q', hq'_eq⟩ := card_eq_one.mp hc1
      have hq'm : q' ∈ (t₁ ∩ Q).erase q := by rw [hq'_eq]; exact mem_singleton_self _
      have hq'q : q' ≠ q := (mem_erase.mp hq'm).1
      have hq'Q : q' ∈ Q := (mem_inter.mp (mem_erase.mp hq'm).2).2
      have ht1_elems : ∀ x ∈ t₁, x = u₁ ∨ x = q ∨ x = q' := by
        intro x hxt1
        by_cases hxu1 : x = u₁
        · exact Or.inl hxu1
        · right
          have hxQ : x ∈ Q := by
            have hxv0 : x ≠ v₀ := fun h => by
              subst h; have := hv₀ t₁ (mem_filter.mp ht1T).1 hxt1; have := triple_card_eq3 hmax ht1T; omega
            refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv0, mem_univ x⟩, ?_⟩
            intro hxR; exact hxu1 (honly_u t₁ ht1R u₁ (by simp [R]) hu1t1 x hxR hxt1)
          by_cases hxq : x = q
          · exact Or.inl hxq
          · exact Or.inr (mem_singleton.mp (hq'_eq ▸ mem_erase.mpr ⟨hxq, mem_inter.mpr ⟨hxt1, hxQ⟩⟩))
      -- q' cannot be in both t₃ and t₄ (else {u₃, q'} ⊆ t₃ ∩ t₄)
      have hq'_not_both : ¬ (q' ∈ t₃ ∧ q' ∈ t₄) := by
        rintro ⟨h3, h4⟩
        have hsub : ({u₃, q'} : Block) ⊆ t₃ ∩ t₄ := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact mem_inter.mpr ⟨hu3t3, hu3t4⟩
          · exact mem_inter.mpr ⟨h3, h4⟩
        have h2 : 2 ≤ (t₃ ∩ t₄).card := by
          have hp : ({u₃, q'} : Block).card = 2 := card_pair (hQ_ne_u3 q' hq'Q).symm
          exact hp ▸ card_le_card hsub
        have := hlin t₃ (mem_filter.mp ht3T).1 t₄ (mem_filter.mp ht4T).1 ht34
        omega
      by_cases hq'3 : q' ∈ t₃
      · right; right; rw [disjoint_left]; intro x hxt1 hxt4
        rcases ht1_elems x hxt1 with rfl | rfl | rfl
        · exact hu1_nt4 hxt4
        · exact hq_not_34.2 hxt4
        · exact hq'_not_both ⟨hq'3, hxt4⟩
      · right; left; rw [disjoint_left]; intro x hxt1 hxt3
        rcases ht1_elems x hxt1 with rfl | rfl | rfl
        · exact hu1_nt3 hxt3
        · exact hq_not_34.1 hxt3
        · exact hq'3 hxt3
  -- Common membership helper for TQ
  have hA_P : ∀ a ∈ TQ, a ∈ P 0 ∨ a ∈ P 1 ∨ a ∈ P 2 ∨ a ∈ P 3 := by
    intro a ha
    have ha' : a ∈ (univ : Finset (Fin 4)).biUnion P := hPbi.symm ▸ ha
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha'
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  have hT_split : ∀ a ∈ TSet L, a ∈ TQ ∨ a = t₁ ∨ a = t₂ ∨ a = t₃ ∨ a = t₄ := by
    intro a ha
    by_cases haQ : a ∈ TQ
    · exact Or.inl haQ
    · right
      have hm : a ∈ Trest := mem_sdiff.mpr ⟨ha, haQ⟩
      rw [hTrest_eq] at hm; simpa only [mem_insert, mem_singleton] using hm
  -- Case split on Disjoint t₁ t₂ vs Disjoint t₁ t₃ (symmetric with t₄)
  rcases hdisj_choice with hd12 | hd13_or_14
  · -- Case 1: Disjoint t₁ t₂. Color 4 = {t₁, t₂}, Color 5 = {t₃}, Color 6 = {t₄}
    obtain ⟨p₁, hp1Q, hp1_f⟩ := hex_pt (t₃ ∪ t₁) (by have := hcap_un t₃ t₁; omega)
    obtain ⟨p₂, hp2Q, hp2_f⟩ := hex_pt (insert p₁ (t₃ ∪ t₂)) (by
      have := hcap_ins p₁ (t₃ ∪ t₂); have := hcap_un t₃ t₂; omega)
    obtain ⟨p₀, hp0Q, hp0_f⟩ := hex_pt (insert a₃ (insert p₂ (insert p₁ t₃))) (by
      have := hcap_ins a₃ (insert p₂ (insert p₁ t₃))
      have := hcap_ins p₂ (insert p₁ t₃); have := hcap_ins p₁ t₃; omega)
    obtain ⟨q₁, hq1Q, hq1_f⟩ := hex_pt (insert p₁ (t₄ ∪ t₁)) (by
      have := hcap_ins p₁ (t₄ ∪ t₁); have := hcap_un t₄ t₁; omega)
    obtain ⟨q₂, hq2Q, hq2_f⟩ := hex_pt (insert p₂ (insert q₁ (t₄ ∪ t₂))) (by
      have := hcap_ins p₂ (insert q₁ (t₄ ∪ t₂)); have := hcap_ins q₁ (t₄ ∪ t₂)
      have := hcap_un t₄ t₂; omega)
    obtain ⟨q₀, hq0Q, hq0_f⟩ := hex_pt (insert p₀ (insert a₃ (insert q₂ (insert q₁ t₄)))) (by
      have := hcap_ins p₀ (insert a₃ (insert q₂ (insert q₁ t₄)))
      have := hcap_ins a₃ (insert q₂ (insert q₁ t₄))
      have := hcap_ins q₂ (insert q₁ t₄); have := hcap_ins q₁ t₄; omega)
    obtain ⟨r₀, hr0Q, hr0_f⟩ := hex_pt (insert q₀ (insert p₀ (insert a₃ (t₁ ∪ t₂)))) (by
      have := hcap_ins q₀ (insert p₀ (insert a₃ (t₁ ∪ t₂)))
      have := hcap_ins p₀ (insert a₃ (t₁ ∪ t₂))
      have := hcap_ins a₃ (t₁ ∪ t₂); have := hcap_un t₁ t₂; omega)
    simp only [mem_insert, mem_union, not_or] at hp1_f hp2_f hp0_f hq1_f hq2_f hq0_f hr0_f
    let c : ↑(TSet L) → Fin 7 := fun A =>
      if A.1 ∈ P 0 then 0 else if A.1 ∈ P 1 then 1 else if A.1 ∈ P 2 then 2
      else if A.1 ∈ P 3 then 3 else if A.1 = t₁ ∨ A.1 = t₂ then 4
      else if A.1 = t₃ then 5 else 6
    have hc_mem : ∀ A : ↑(TSet L),
        (c A = 0 → A.1 ∈ P 0) ∧ (c A = 1 → A.1 ∈ P 1) ∧ (c A = 2 → A.1 ∈ P 2) ∧
        (c A = 3 → A.1 ∈ P 3) ∧ (c A = 4 → A.1 = t₁ ∨ A.1 = t₂) ∧
        (c A = 5 → A.1 = t₃) ∧ (c A = 6 → A.1 = t₄) := by
      intro A
      simp only [c]
      by_cases h0 : A.1 ∈ P 0
      · rw [if_pos h0]; exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h0]
      by_cases h1 : A.1 ∈ P 1
      · rw [if_pos h1]; exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h1]
      by_cases h2 : A.1 ∈ P 2
      · rw [if_pos h2]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h2]
      by_cases h3 : A.1 ∈ P 3
      · rw [if_pos h3]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h3, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h3]
      by_cases h4 : A.1 = t₁ ∨ A.1 = t₂
      · rw [if_pos h4]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h4, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h4]
      by_cases h5 : A.1 = t₃
      · rw [if_pos h5]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h5, fun h => absurd h (by decide)⟩
      rw [if_neg h5]
      refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
      rcases hT_split A.1 A.2 with hQ | h | h | h | h
      · rcases hA_P A.1 hQ with p0 | p1 | p2 | p3
        · exact absurd p0 h0
        · exact absurd p1 h1
        · exact absurd p2 h2
        · exact absurd p3 h3
      · exact absurd (Or.inl h) h4
      · exact absurd (Or.inr h) h4
      · exact absurd h h5
      · exact h
    have hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
      intro A B hAB ⟨x, hx⟩ hc
      have hAB' : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
      have hdisj : Disjoint A.1 B.1 → False := fun hd =>
        disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
      have hA := hc_mem A; have hB := hc_mem B
      generalize hci : c A = ci
      fin_cases ci
      · exact hdisj (hPdisj 0 _ (hA.1 hci) _ (hB.1 (hc.symm.trans hci)) hAB')
      · exact hdisj (hPdisj 1 _ (hA.2.1 hci) _ (hB.2.1 (hc.symm.trans hci)) hAB')
      · exact hdisj (hPdisj 2 _ (hA.2.2.1 hci) _ (hB.2.2.1 (hc.symm.trans hci)) hAB')
      · exact hdisj (hPdisj 3 _ (hA.2.2.2.1 hci) _ (hB.2.2.2.1 (hc.symm.trans hci)) hAB')
      · rcases hA.2.2.2.2.1 hci with hA1 | hA2 <;> rcases hB.2.2.2.2.1 (hc.symm.trans hci) with hB1 | hB2
        · exact hAB' (hA1.trans hB1.symm)
        · rw [hA1, hB2] at hdisj; exact hdisj hd12
        · rw [hA2, hB1] at hdisj; exact hdisj hd12.symm
        · exact hAB' (hA2.trans hB2.symm)
      · exact hAB' ((hA.2.2.2.2.2.1 hci).trans (hB.2.2.2.2.2.1 (hc.symm.trans hci)).symm)
      · exact hAB' ((hA.2.2.2.2.2.2 hci).trans (hB.2.2.2.2.2.2 (hc.symm.trans hci)).symm)
    let N : Fin 7 → Space := fun i =>
      match i with
      | ⟨0, _⟩ => {{u₁, u₂}, {v₀, u₃}}
      | ⟨1, _⟩ => {{u₁, u₃}, {v₀, u₂}}
      | ⟨2, _⟩ => {{u₂, u₃}, {v₀, u₁}}
      | ⟨3, _⟩ => {{v₀, a₃}}
      | ⟨4, _⟩ => {{v₀, r₀}}
      | ⟨5, _⟩ => {{u₁, p₁}, {u₂, p₂}, {v₀, p₀}}
      | ⟨6, _⟩ => {{u₁, q₁}, {u₂, q₂}, {v₀, q₀}}
    have hN_sub : ∀ i, N i ⊆ PSet L := by
      intro i e he; fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
      · rcases he with rfl | rfl; exact hp_u12; exact cone_pair_mem hsize hlin hcov hd0 hv03
      · rcases he with rfl | rfl; exact hp_u13; exact cone_pair_mem hsize hlin hcov hd0 hv02
      · rcases he with rfl | rfl; exact hp_u23; exact cone_pair_mem hsize hlin hcov hd0 hv01
      · rw [he]; exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 a₃ ha₃Q)
      · rw [he]; exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 r₀ hr0Q)
      · rcases he with rfl | rfl | rfl
        · exact hp_u1Q p₁ hp1Q hp1_f.2
        · exact hp_u2Q p₂ hp2Q hp2_f.2.2
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 p₀ hp0Q)
      · rcases he with rfl | rfl | rfl
        · exact hp_u1Q q₁ hq1Q hq1_f.2.2
        · exact hp_u2Q q₂ hq2Q hq2_f.2.2.2
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 q₀ hq0Q)
    have hN_match : ∀ i, ∀ e1 ∈ N i, ∀ e2 ∈ N i, e1 ≠ e2 → Disjoint e1 e2 := by
      intro i e1 he1 e2 he2 hne; fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he1 he2
      · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne hv01 h13 hv02 h23
        · exact (disjoint_pair_of_ne hv01 h13 hv02 h23).symm
      · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne hv01 h12 hv03 h23.symm
        · exact (disjoint_pair_of_ne hv01 h12 hv03 h23.symm).symm
      · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne hv02 h12.symm hv03 h13.symm
        · exact (disjoint_pair_of_ne hv02 h12.symm hv03 h13.symm).symm
      · exact absurd (he1.trans he2.symm) hne
      · exact absurd (he1.trans he2.symm) hne
      · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne h12 (hQ_ne_u1 p₂ hp2Q).symm (hQ_ne_u2 p₁ hp1Q) (Ne.symm hp2_f.1)
        · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 p₀ hp0Q).symm (hQ_ne_v0 p₁ hp1Q) (Ne.symm hp0_f.2.2.1)
        · exact (disjoint_pair_of_ne h12 (hQ_ne_u1 p₂ hp2Q).symm (hQ_ne_u2 p₁ hp1Q) (Ne.symm hp2_f.1)).symm
        · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 p₀ hp0Q).symm (hQ_ne_v0 p₂ hp2Q) (Ne.symm hp0_f.2.1)
        · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 p₀ hp0Q).symm (hQ_ne_v0 p₁ hp1Q) (Ne.symm hp0_f.2.2.1)).symm
        · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 p₀ hp0Q).symm (hQ_ne_v0 p₂ hp2Q) (Ne.symm hp0_f.2.1)).symm
      · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne h12 (hQ_ne_u1 q₂ hq2Q).symm (hQ_ne_u2 q₁ hq1Q) (Ne.symm hq2_f.2.1)
        · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 q₀ hq0Q).symm (hQ_ne_v0 q₁ hq1Q) (Ne.symm hq0_f.2.2.2.1)
        · exact (disjoint_pair_of_ne h12 (hQ_ne_u1 q₂ hq2Q).symm (hQ_ne_u2 q₁ hq1Q) (Ne.symm hq2_f.2.1)).symm
        · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 q₀ hq0Q).symm (hQ_ne_v0 q₂ hq2Q) (Ne.symm hq0_f.2.2.1)
        · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 q₀ hq0Q).symm (hQ_ne_v0 q₁ hq1Q) (Ne.symm hq0_f.2.2.2.1)).symm
        · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 q₀ hq0Q).symm (hQ_ne_v0 q₂ hq2Q) (Ne.symm hq0_f.2.2.1)).symm
    have hN_avoid : ∀ A : ↑(TSet L), ∀ e ∈ N (c A), Disjoint A.1 e := by
      intro A e he
      have hv0A : v₀ ∉ A.1 := fun h => by
        have := hv₀ A.1 (mem_filter.mp A.2).1 h; have := triple_card_eq3 hmax A.2; omega
      have hA := hc_mem A
      generalize hci : c A = ci
      fin_cases ci <;> rw [hci] at he <;> simp only [N, mem_insert, mem_singleton] at he
      · rcases he with rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 0 (hA.1 hci)) h)).2 (by simp [R])
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 0 (hA.1 hci)) h)).2 (by simp [R])
        · exact hv0A
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 0 (hA.1 hci)) h)).2 (by simp [R])
      · rcases he with rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 1 (hA.2.1 hci)) h)).2 (by simp [R])
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 1 (hA.2.1 hci)) h)).2 (by simp [R])
        · exact hv0A
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 1 (hA.2.1 hci)) h)).2 (by simp [R])
      · rcases he with rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 2 (hA.2.2.1 hci)) h)).2 (by simp [R])
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 2 (hA.2.2.1 hci)) h)).2 (by simp [R])
        · exact hv0A
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 2 (hA.2.2.1 hci)) h)).2 (by simp [R])
      · rw [he, disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hv0A
        · exact fun h => ha₃P3 (mem_biUnion.mpr ⟨A.1, hA.2.2.2.1 hci, h⟩)
      · rw [he, disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hv0A
        · rcases hA.2.2.2.2.1 hci with h1 | h2
          · rw [h1]; exact hr0_f.2.2.2.1
          · rw [h2]; exact hr0_f.2.2.2.2
      · have hA3 := hA.2.2.2.2.2.1 hci; rw [hA3]
        rcases he with rfl | rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact hu1_nt3
        · exact hp1_f.1
        · exact hu2_nt3
        · exact hp2_f.2.1
        · exact hA3 ▸ hv0A
        · exact hp0_f.2.2.2
      · have hA4 := hA.2.2.2.2.2.2 hci; rw [hA4]
        rcases he with rfl | rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact hu1_nt4
        · exact hq1_f.2.1
        · exact hu2_nt4
        · exact hq2_f.2.2.1
        · exact hA4 ▸ hv0A
        · exact hq0_f.2.2.2.2
    have hN_unique : ∀ i j : Fin 7, i ≠ j → Disjoint (N i) (N j) := by
      let owner (e : Block) : Fin 7 :=
        if v₀ ∈ e then
          if u₃ ∈ e then 0 else if u₂ ∈ e then 1 else if u₁ ∈ e then 2 else
          if a₃ ∈ e then 3 else if r₀ ∈ e then 4 else if p₀ ∈ e then 5 else 6
        else if u₁ ∈ e then
          if u₂ ∈ e then 0 else if u₃ ∈ e then 1 else if p₁ ∈ e then 5 else 6
        else
          if u₃ ∈ e then 2 else if p₂ ∈ e then 5 else 6
      have hmp (x y z : Point) : z ∈ ({x, y} : Block) ↔ z = x ∨ z = y := by simp
      have hown : ∀ i : Fin 7, ∀ e ∈ N i, owner e = i := by
        intro i e he; fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
        · rcases he with rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hv02 h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]; rfl
        · rcases he with rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hv03 h.symm),
              if_neg (by rintro (h | h); exact h12 h.symm; exact h23 h)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv03 h; exact h23 h.symm)]; rfl
        · rcases he with rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hv03 h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact h13 h)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv03 h; exact h13 h.symm),
              if_neg (by rintro (h | h); exact hv02 h; exact h12 h.symm)]; rfl
        · rw [he]; simp only [owner, hmp, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hv03 h; exact hQ_ne_u3 a₃ ha₃Q h.symm),
            if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 a₃ ha₃Q h.symm),
            if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 a₃ ha₃Q h.symm)]; rfl
        · rw [he]; simp only [owner, hmp, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hv03 h; exact hQ_ne_u3 r₀ hr0Q h.symm),
            if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 r₀ hr0Q h.symm),
            if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 r₀ hr0Q h.symm),
            if_neg (by rintro (h | h); exact hQ_ne_v0 a₃ ha₃Q h; exact hr0_f.2.2.1 h.symm)]; rfl
        · rcases he with rfl | rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 p₁ hp1Q h.symm),
              if_neg (by rintro (h | h); exact h12 h.symm; exact hQ_ne_u2 p₁ hp1Q h.symm),
              if_neg (by rintro (h | h); exact h13 h.symm; exact hQ_ne_u3 p₁ hp1Q h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 p₂ hp2Q h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 p₂ hp2Q h.symm),
              if_neg (by rintro (h | h); exact h23 h.symm; exact hQ_ne_u3 p₂ hp2Q h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv03 h; exact hQ_ne_u3 p₀ hp0Q h.symm),
              if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 p₀ hp0Q h.symm),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 p₀ hp0Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 a₃ ha₃Q h; exact hp0_f.1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 r₀ hr0Q h; exact hr0_f.2.1 h)]; rfl
        · rcases he with rfl | rfl | rfl
          · simp only [owner, hmp, true_or, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 q₁ hq1Q h.symm),
              if_neg (by rintro (h | h); exact h12 h.symm; exact hQ_ne_u2 q₁ hq1Q h.symm),
              if_neg (by rintro (h | h); exact h13 h.symm; exact hQ_ne_u3 q₁ hq1Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u1 p₁ hp1Q h; exact hq1_f.1 h.symm)]; rfl
          · simp only [owner, hmp, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 q₂ hq2Q h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 q₂ hq2Q h.symm),
              if_neg (by rintro (h | h); exact h23 h.symm; exact hQ_ne_u3 q₂ hq2Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u2 p₂ hp2Q h; exact hq2_f.1 h.symm)]; rfl
          · simp only [owner, hmp, true_or, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv03 h; exact hQ_ne_u3 q₀ hq0Q h.symm),
              if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 q₀ hq0Q h.symm),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 q₀ hq0Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 a₃ ha₃Q h; exact hq0_f.2.1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 r₀ hr0Q h; exact hr0_f.1 h),
              if_neg (by rintro (h | h); exact hQ_ne_v0 p₀ hp0Q h; exact hq0_f.1 h.symm)]; rfl
      intro i j hij; rw [disjoint_left]; intro e hei hej
      exact hij ((hown i e hei).symm.trans (hown j e hej))
    have hdeg_nonQ : ∀ v, v ∉ Q → deg (PSet L \ Absorbed N) v ≤ 4 := by
      intro v hv
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
      by_cases hv0 : v = v₀
      · subst v
        let S7 : Space := {({v₀, u₃} : Block), ({v₀, u₂} : Block), ({v₀, u₁} : Block), ({v₀, a₃} : Block), ({v₀, r₀} : Block), ({v₀, p₀} : Block), ({v₀, q₀} : Block)}
        have h7 : S7.card = 7 := by
          have pne := fun {x y : Point} (hx : x ≠ v₀) (hy : y ≠ v₀) (hxy : x ≠ y) =>
            pair_ne_of_left_eq hx hy hxy
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv03 hv02 h23.symm, pne hv03 hv01 h13.symm, pne hv03 (hQ_ne_v0 a₃ ha₃Q) (hQ_ne_u3 a₃ ha₃Q).symm, pne hv03 (hQ_ne_v0 r₀ hr0Q) (hQ_ne_u3 r₀ hr0Q).symm, pne hv03 (hQ_ne_v0 p₀ hp0Q) (hQ_ne_u3 p₀ hp0Q).symm, pne hv03 (hQ_ne_v0 q₀ hq0Q) (hQ_ne_u3 q₀ hq0Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv02 hv01 h12.symm, pne hv02 (hQ_ne_v0 a₃ ha₃Q) (hQ_ne_u2 a₃ ha₃Q).symm, pne hv02 (hQ_ne_v0 r₀ hr0Q) (hQ_ne_u2 r₀ hr0Q).symm, pne hv02 (hQ_ne_v0 p₀ hp0Q) (hQ_ne_u2 p₀ hp0Q).symm, pne hv02 (hQ_ne_v0 q₀ hq0Q) (hQ_ne_u2 q₀ hq0Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv01 (hQ_ne_v0 a₃ ha₃Q) (hQ_ne_u1 a₃ ha₃Q).symm, pne hv01 (hQ_ne_v0 r₀ hr0Q) (hQ_ne_u1 r₀ hr0Q).symm, pne hv01 (hQ_ne_v0 p₀ hp0Q) (hQ_ne_u1 p₀ hp0Q).symm, pne hv01 (hQ_ne_v0 q₀ hq0Q) (hQ_ne_u1 q₀ hq0Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_v0 a₃ ha₃Q) (hQ_ne_v0 r₀ hr0Q) (Ne.symm hr0_f.2.2.1), pne (hQ_ne_v0 a₃ ha₃Q) (hQ_ne_v0 p₀ hp0Q) (Ne.symm hp0_f.1), pne (hQ_ne_v0 a₃ ha₃Q) (hQ_ne_v0 q₀ hq0Q) (Ne.symm hq0_f.2.1)⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_v0 r₀ hr0Q) (hQ_ne_v0 p₀ hp0Q) hr0_f.2.1, pne (hQ_ne_v0 r₀ hr0Q) (hQ_ne_v0 q₀ hq0Q) hr0_f.1⟩),
            card_insert_of_notMem (by simp only [mem_singleton]; exact pne (hQ_ne_v0 p₀ hp0Q) (hQ_ne_v0 q₀ hq0Q) (Ne.symm hq0_f.1)),
            card_singleton]
        have hle := deg_sdiff_ge_of_edges hN_sub v₀ (E' := S7)
          (by intro e he; simp only [S7, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨4, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
          (by intro e he; simp only [S7, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        rw [h7] at hle; omega
      · have hvR : v ∈ R := by
          by_contra h; exact hv (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ v⟩, h⟩)
        simp only [R, mem_insert, mem_singleton] at hvR
        rcases hvR with h | h | h
        · subst v; let S5 : Space := {({u₁, u₂} : Block), ({u₁, u₃} : Block), ({v₀, u₁} : Block), ({u₁, p₁} : Block), ({u₁, q₁} : Block)}
          have h5 : S5.card = 5 := by
            have pne := fun {x y : Point} (hx : x ≠ u₁) (hy : y ≠ u₁) (hxy : x ≠ y) =>
              pair_ne_of_left_eq hx hy hxy
            have hvu : ∀ x : Point, x ≠ v₀ → ({u₁, x} : Block) ≠ {v₀, u₁} := fun x hx =>
              (pair_ne_of_disj_pt hv01.symm hx.symm).symm
            rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne h12.symm h13.symm h23, hvu u₂ hv02, pne h12.symm (hQ_ne_u1 p₁ hp1Q) (hQ_ne_u2 p₁ hp1Q).symm, pne h12.symm (hQ_ne_u1 q₁ hq1Q) (hQ_ne_u2 q₁ hq1Q).symm⟩),
              card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨hvu u₃ hv03, pne h13.symm (hQ_ne_u1 p₁ hp1Q) (hQ_ne_u3 p₁ hp1Q).symm, pne h13.symm (hQ_ne_u1 q₁ hq1Q) (hQ_ne_u3 q₁ hq1Q).symm⟩),
              card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨(hvu p₁ (hQ_ne_v0 p₁ hp1Q)).symm, (hvu q₁ (hQ_ne_v0 q₁ hq1Q)).symm⟩),
              card_insert_of_notMem (by simp only [mem_singleton]; exact pne (hQ_ne_u1 p₁ hp1Q) (hQ_ne_u1 q₁ hq1Q) (Ne.symm hq1_f.1)),
              card_singleton]
          have hle := deg_sdiff_ge_of_edges hN_sub u₁ (E' := S5)
            (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl
                · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
            (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl <;> simp)
          rw [h5] at hle; omega
        · subst v; let S5 : Space := {({u₁, u₂} : Block), ({v₀, u₂} : Block), ({u₂, u₃} : Block), ({u₂, p₂} : Block), ({u₂, q₂} : Block)}
          have h5 : S5.card = 5 := by
            have hmem2 : ∀ a b : Point, a ≠ u₂ → b ≠ u₂ → a ≠ b → ({u₂, a} : Block) ≠ {u₂, b} :=
              fun a b ha hb hab => pair_ne_of_left_eq ha hb hab
            have hne_l : ∀ x y : Point, x ≠ u₂ → x ≠ y → ({x, u₂} : Block) ≠ {u₂, y} := fun x y hx hxy =>
              pair_ne_of_disj_pt hx hxy
            rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pair_ne_of_disj_pt hv01 h12, hne_l u₁ u₃ h12 h13, hne_l u₁ p₂ h12 (hQ_ne_u1 p₂ hp2Q).symm, hne_l u₁ q₂ h12 (hQ_ne_u1 q₂ hq2Q).symm⟩),
              card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨hne_l v₀ u₃ hv02.symm hv03.symm, hne_l v₀ p₂ hv02.symm (hQ_ne_v0 p₂ hp2Q).symm, hne_l v₀ q₂ hv02.symm (hQ_ne_v0 q₂ hq2Q).symm⟩),
              card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨hmem2 u₃ p₂ h23.symm (hQ_ne_u2 p₂ hp2Q) (hQ_ne_u3 p₂ hp2Q).symm, hmem2 u₃ q₂ h23.symm (hQ_ne_u2 q₂ hq2Q) (hQ_ne_u3 q₂ hq2Q).symm⟩),
              card_insert_of_notMem (by simp only [mem_singleton]; exact hmem2 p₂ q₂ (hQ_ne_u2 p₂ hp2Q) (hQ_ne_u2 q₂ hq2Q) (Ne.symm hq2_f.1)),
              card_singleton]
          have hle := deg_sdiff_ge_of_edges hN_sub u₂ (E' := S5)
            (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl
                · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
            (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl <;> simp)
          rw [h5] at hle; omega
        · subst v; let S3 : Space := {({v₀, u₃} : Block), ({u₁, u₃} : Block), ({u₂, u₃} : Block)}
          have h3 : S3.card = 3 := by
            rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨pair_ne_of_disj_pt hv01.symm hv03.symm, pair_ne_of_disj_pt hv02.symm hv03.symm⟩),
              card_insert_of_notMem (by simp only [mem_singleton]; exact pair_ne_of_disj_pt h12 h13),
              card_singleton]
          have hle := deg_sdiff_ge_of_edges hN_sub u₃ (E' := S3)
            (by intro e he; simp only [S3, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl
                · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩)
            (by intro e he; simp only [S3, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl <;> simp)
          rw [h3] at hle; omega
    have hdeg_le5 : ∀ v, deg (PSet L \ Absorbed N) v ≤ 5 := by
      intro v
      by_cases hvQ : v ∈ Q
      · have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
        have h3 : 3 ≤ deg (TSet L) v := (hdegQ v hvQ).symm.le.trans (card_le_card (filter_subset_filter _ hTQ_sub))
        have hle : deg (PSet L \ Absorbed N) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
        omega
      · exact (hdeg_nonQ v hvQ).trans (by decide)
    exact color_of_simple_seed hsize (by decide) hc_prop
      (Compatible.mk hN_sub hN_match hN_avoid hN_unique) hdeg_le5
      (fun B hB hne => forest_of_eight_on_eight_sub hlin hmax hTQ_sub sdiff_subset hQ8 hTQ_inQ hdegQ
        (fun x hx => by
          by_contra hnotQ
          have hx5 : deg (PSet L \ Absorbed N) x = 5 := (mem_filter.mp (hB hx)).2
          have := hdeg_nonQ x hnotQ; omega) hne)
  · -- Case 2: Disjoint t₁ t₃ ∨ Disjoint t₁ t₄. WLOG pair (t₁, ta) and leave tb
    have hpair_u3 : ∃ ta tb : Block,
        Disjoint t₁ ta ∧ ({ta, tb} : Space) = {t₃, t₄} ∧ ta ≠ tb ∧
        ta ∈ Trest ∧ tb ∈ Trest ∧ (ta ∩ Q).card = 2 ∧ (tb ∩ Q).card = 2 ∧
        u₁ ∉ ta ∧ u₂ ∉ ta ∧ u₁ ∉ tb ∧ u₂ ∉ tb := by
      rcases hd13_or_14 with hd13 | hd14
      · exact ⟨t₃, t₄, hd13, rfl, ht34, ht3R, ht4R, ht3_cap, ht4_cap, hu1_nt3, hu2_nt3, hu1_nt4, hu2_nt4⟩
      · exact ⟨t₄, t₃, hd14, Finset.pair_comm t₄ t₃, ht34.symm, ht4R, ht3R, ht4_cap, ht3_cap, hu1_nt4, hu2_nt4, hu1_nt3, hu2_nt3⟩
    obtain ⟨ta, tb, hd1a, htab_eq, htab, htaR, htbR, hta_cap, htb_cap, hu1_nta, hu2_nta, hu1_ntb, hu2_ntb⟩ := hpair_u3
    -- Color 4 = {t₁, ta}, Color 5 = {t₂}, Color 6 = {tb}
    obtain ⟨p₂, hp2Q, hp2_f⟩ := hex_pt ((t₁ ∪ ta) ∪ t₂) (by
      have := hcap_un (t₁ ∪ ta) t₂; have := hcap_un t₁ ta; omega)
    obtain ⟨p₀, hp0Q, hp0_f⟩ := hex_pt (insert a₃ (insert p₂ (t₁ ∪ ta))) (by
      have := hcap_ins a₃ (insert p₂ (t₁ ∪ ta)); have := hcap_ins p₂ (t₁ ∪ ta); have := hcap_un t₁ ta; omega)
    obtain ⟨q₁, hq1Q, hq1_f⟩ := hex_pt (t₂ ∪ t₁) (by have := hcap_un t₂ t₁; omega)
    obtain ⟨q₀, hq0Q, hq0_f⟩ := hex_pt (insert p₀ (insert a₃ (insert q₁ t₂))) (by
      have := hcap_ins p₀ (insert a₃ (insert q₁ t₂))
      have := hcap_ins a₃ (insert q₁ t₂); have := hcap_ins q₁ t₂; omega)
    obtain ⟨r₁, hr1Q, hr1_f⟩ := hex_pt (insert q₁ (tb ∪ t₁)) (by
      have := hcap_ins q₁ (tb ∪ t₁); have := hcap_un tb t₁; omega)
    obtain ⟨r₂, hr2Q, hr2_f⟩ := hex_pt (insert p₂ (insert r₁ (tb ∪ t₂))) (by
      have := hcap_ins p₂ (insert r₁ (tb ∪ t₂)); have := hcap_ins r₁ (tb ∪ t₂); have := hcap_un tb t₂; omega)
    obtain ⟨r₀, hr0Q, hr0_f⟩ := hex_pt (insert q₀ (insert p₀ (insert a₃ (insert r₂ (insert r₁ tb))))) (by
      have := hcap_ins q₀ (insert p₀ (insert a₃ (insert r₂ (insert r₁ tb))))
      have := hcap_ins p₀ (insert a₃ (insert r₂ (insert r₁ tb)))
      have := hcap_ins a₃ (insert r₂ (insert r₁ tb))
      have := hcap_ins r₂ (insert r₁ tb); have := hcap_ins r₁ tb; omega)
    simp only [mem_insert, mem_union, not_or] at hp2_f hp0_f hq1_f hq0_f hr1_f hr2_f hr0_f
    let c : ↑(TSet L) → Fin 7 := fun A =>
      if A.1 ∈ P 0 then 0 else if A.1 ∈ P 1 then 1 else if A.1 ∈ P 2 then 2
      else if A.1 ∈ P 3 then 3 else if A.1 = t₁ ∨ A.1 = ta then 4
      else if A.1 = t₂ then 5 else 6
    have hc_mem : ∀ A : ↑(TSet L),
        (c A = 0 → A.1 ∈ P 0) ∧ (c A = 1 → A.1 ∈ P 1) ∧ (c A = 2 → A.1 ∈ P 2) ∧
        (c A = 3 → A.1 ∈ P 3) ∧ (c A = 4 → A.1 = t₁ ∨ A.1 = ta) ∧
        (c A = 5 → A.1 = t₂) ∧ (c A = 6 → A.1 = tb) := by
      intro A
      simp only [c]
      by_cases h0 : A.1 ∈ P 0
      · rw [if_pos h0]; exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h0]
      by_cases h1 : A.1 ∈ P 1
      · rw [if_pos h1]; exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h1]
      by_cases h2 : A.1 ∈ P 2
      · rw [if_pos h2]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h2]
      by_cases h3 : A.1 ∈ P 3
      · rw [if_pos h3]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h3, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h3]
      by_cases h4 : A.1 = t₁ ∨ A.1 = ta
      · rw [if_pos h4]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h4, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h4]
      by_cases h5 : A.1 = t₂
      · rw [if_pos h5]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h5, fun h => absurd h (by decide)⟩
      rw [if_neg h5]
      refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
      rcases hT_split A.1 A.2 with hQ | h | h | h34 | h34
      · rcases hA_P A.1 hQ with p0 | p1 | p2 | p3
        · exact absurd p0 h0
        · exact absurd p1 h1
        · exact absurd p2 h2
        · exact absurd p3 h3
      · exact absurd (Or.inl h) h4
      · exact absurd h h5
      · have hm : A.1 ∈ ({ta, tb} : Space) := htab_eq ▸ by simp [h34]
        simp only [mem_insert, mem_singleton] at hm
        exact hm.resolve_left (fun ha => h4 (Or.inr ha))
      · have hm : A.1 ∈ ({ta, tb} : Space) := htab_eq ▸ by simp [h34]
        simp only [mem_insert, mem_singleton] at hm
        exact hm.resolve_left (fun ha => h4 (Or.inr ha))
    have hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
      intro A B hAB ⟨x, hx⟩ hc
      have hAB' : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
      have hdisj : Disjoint A.1 B.1 → False := fun hd =>
        disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
      have hA := hc_mem A; have hB := hc_mem B
      generalize hci : c A = ci
      fin_cases ci
      · exact hdisj (hPdisj 0 _ (hA.1 hci) _ (hB.1 (hc.symm.trans hci)) hAB')
      · exact hdisj (hPdisj 1 _ (hA.2.1 hci) _ (hB.2.1 (hc.symm.trans hci)) hAB')
      · exact hdisj (hPdisj 2 _ (hA.2.2.1 hci) _ (hB.2.2.1 (hc.symm.trans hci)) hAB')
      · exact hdisj (hPdisj 3 _ (hA.2.2.2.1 hci) _ (hB.2.2.2.1 (hc.symm.trans hci)) hAB')
      · rcases hA.2.2.2.2.1 hci with hA1 | hAa <;> rcases hB.2.2.2.2.1 (hc.symm.trans hci) with hB1 | hBa
        · exact hAB' (hA1.trans hB1.symm)
        · rw [hA1, hBa] at hdisj; exact hdisj hd1a
        · rw [hAa, hB1] at hdisj; exact hdisj hd1a.symm
        · exact hAB' (hAa.trans hBa.symm)
      · exact hAB' ((hA.2.2.2.2.2.1 hci).trans (hB.2.2.2.2.2.1 (hc.symm.trans hci)).symm)
      · exact hAB' ((hA.2.2.2.2.2.2 hci).trans (hB.2.2.2.2.2.2 (hc.symm.trans hci)).symm)
    let N : Fin 7 → Space := fun i =>
      match i with
      | ⟨0, _⟩ => {{u₁, u₂}, {v₀, u₃}}
      | ⟨1, _⟩ => {{u₁, u₃}, {v₀, u₂}}
      | ⟨2, _⟩ => {{u₂, u₃}, {v₀, u₁}}
      | ⟨3, _⟩ => {{v₀, a₃}}
      | ⟨4, _⟩ => {{u₂, p₂}, {v₀, p₀}}
      | ⟨5, _⟩ => {{u₁, q₁}, {v₀, q₀}}
      | ⟨6, _⟩ => {{u₁, r₁}, {u₂, r₂}, {v₀, r₀}}
    have hN_sub : ∀ i, N i ⊆ PSet L := by
      intro i e he; fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
      · rcases he with rfl | rfl; exact hp_u12; exact cone_pair_mem hsize hlin hcov hd0 hv03
      · rcases he with rfl | rfl; exact hp_u13; exact cone_pair_mem hsize hlin hcov hd0 hv02
      · rcases he with rfl | rfl; exact hp_u23; exact cone_pair_mem hsize hlin hcov hd0 hv01
      · rw [he]; exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 a₃ ha₃Q)
      · rcases he with rfl | rfl
        · exact hp_u2Q p₂ hp2Q hp2_f.2
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 p₀ hp0Q)
      · rcases he with rfl | rfl
        · exact hp_u1Q q₁ hq1Q hq1_f.2
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 q₀ hq0Q)
      · rcases he with rfl | rfl | rfl
        · exact hp_u1Q r₁ hr1Q hr1_f.2.2
        · exact hp_u2Q r₂ hr2Q hr2_f.2.2.2
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 r₀ hr0Q)
    have hN_match : ∀ i, ∀ e1 ∈ N i, ∀ e2 ∈ N i, e1 ≠ e2 → Disjoint e1 e2 := by
      intro i e1 he1 e2 he2 hne; fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he1 he2
      · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne hv01 h13 hv02 h23
        · exact (disjoint_pair_of_ne hv01 h13 hv02 h23).symm
      · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne hv01 h12 hv03 h23.symm
        · exact (disjoint_pair_of_ne hv01 h12 hv03 h23.symm).symm
      · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne hv02 h12.symm hv03 h13.symm
        · exact (disjoint_pair_of_ne hv02 h12.symm hv03 h13.symm).symm
      · exact absurd (he1.trans he2.symm) hne
      · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 p₀ hp0Q).symm (hQ_ne_v0 p₂ hp2Q) (Ne.symm hp0_f.2.1)
        · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 p₀ hp0Q).symm (hQ_ne_v0 p₂ hp2Q) (Ne.symm hp0_f.2.1)).symm
      · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 q₀ hq0Q).symm (hQ_ne_v0 q₁ hq1Q) (Ne.symm hq0_f.2.2.1)
        · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 q₀ hq0Q).symm (hQ_ne_v0 q₁ hq1Q) (Ne.symm hq0_f.2.2.1)).symm
      · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne h12 (hQ_ne_u1 r₂ hr2Q).symm (hQ_ne_u2 r₁ hr1Q) (Ne.symm hr2_f.2.1)
        · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 r₀ hr0Q).symm (hQ_ne_v0 r₁ hr1Q) (Ne.symm hr0_f.2.2.2.2.1)
        · exact (disjoint_pair_of_ne h12 (hQ_ne_u1 r₂ hr2Q).symm (hQ_ne_u2 r₁ hr1Q) (Ne.symm hr2_f.2.1)).symm
        · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 r₀ hr0Q).symm (hQ_ne_v0 r₂ hr2Q) (Ne.symm hr0_f.2.2.2.1)
        · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 r₀ hr0Q).symm (hQ_ne_v0 r₁ hr1Q) (Ne.symm hr0_f.2.2.2.2.1)).symm
        · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 r₀ hr0Q).symm (hQ_ne_v0 r₂ hr2Q) (Ne.symm hr0_f.2.2.2.1)).symm
    have hN_avoid : ∀ A : ↑(TSet L), ∀ e ∈ N (c A), Disjoint A.1 e := by
      intro A e he
      have hv0A : v₀ ∉ A.1 := fun h => by
        have := hv₀ A.1 (mem_filter.mp A.2).1 h; have := triple_card_eq3 hmax A.2; omega
      have hA := hc_mem A
      generalize hci : c A = ci
      fin_cases ci <;> rw [hci] at he <;> simp only [N, mem_insert, mem_singleton] at he
      · rcases he with rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 0 (hA.1 hci)) h)).2 (by simp [R])
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 0 (hA.1 hci)) h)).2 (by simp [R])
        · exact hv0A
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 0 (hA.1 hci)) h)).2 (by simp [R])
      · rcases he with rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 1 (hA.2.1 hci)) h)).2 (by simp [R])
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 1 (hA.2.1 hci)) h)).2 (by simp [R])
        · exact hv0A
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 1 (hA.2.1 hci)) h)).2 (by simp [R])
      · rcases he with rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 2 (hA.2.2.1 hci)) h)).2 (by simp [R])
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 2 (hA.2.2.1 hci)) h)).2 (by simp [R])
        · exact hv0A
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPsub 2 (hA.2.2.1 hci)) h)).2 (by simp [R])
      · rw [he, disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hv0A
        · exact fun h => ha₃P3 (mem_biUnion.mpr ⟨A.1, hA.2.2.2.1 hci, h⟩)
      · rcases he with rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · rcases hA.2.2.2.2.1 hci with h1 | ha
          · rw [h1]; exact hu2_nt1
          · rw [ha]; exact hu2_nta
        · rcases hA.2.2.2.2.1 hci with h1 | ha
          · rw [h1]; exact hp2_f.1.1
          · rw [ha]; exact hp2_f.1.2
        · exact hv0A
        · rcases hA.2.2.2.2.1 hci with h1 | ha
          · rw [h1]; exact hp0_f.2.2.1
          · rw [ha]; exact hp0_f.2.2.2
      · have hA2 := hA.2.2.2.2.2.1 hci; rw [hA2]
        rcases he with rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact hu1_nt2
        · exact hq1_f.1
        · exact hA2 ▸ hv0A
        · exact hq0_f.2.2.2
      · have hAb := hA.2.2.2.2.2.2 hci; rw [hAb]
        rcases he with rfl | rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact hu1_ntb
        · exact hr1_f.2.1
        · exact hu2_ntb
        · exact hr2_f.2.2.1
        · exact hAb ▸ hv0A
        · exact hr0_f.2.2.2.2.2
    have hN_unique : ∀ i j : Fin 7, i ≠ j → Disjoint (N i) (N j) := by
      let owner (e : Block) : Fin 7 :=
        if v₀ ∈ e then
          if u₃ ∈ e then 0 else if u₂ ∈ e then 1 else if u₁ ∈ e then 2 else
          if a₃ ∈ e then 3 else if p₀ ∈ e then 4 else if q₀ ∈ e then 5 else 6
        else if u₁ ∈ e then
          if u₂ ∈ e then 0 else if u₃ ∈ e then 1 else if q₁ ∈ e then 5 else 6
        else
          if u₃ ∈ e then 2 else if p₂ ∈ e then 4 else 6
      have hmp (x y z : Point) : z ∈ ({x, y} : Block) ↔ z = x ∨ z = y := by simp
      have hown : ∀ i : Fin 7, ∀ e ∈ N i, owner e = i := by
        intro i e he; fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
        · rcases he with rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hv02 h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]; rfl
        · rcases he with rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hv03 h.symm),
              if_neg (by rintro (h | h); exact h12 h.symm; exact h23 h)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv03 h; exact h23 h.symm)]; rfl
        · rcases he with rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hv03 h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact h13 h)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv03 h; exact h13 h.symm),
              if_neg (by rintro (h | h); exact hv02 h; exact h12 h.symm)]; rfl
        · rw [he]; simp only [owner, hmp, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hv03 h; exact hQ_ne_u3 a₃ ha₃Q h.symm),
            if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 a₃ ha₃Q h.symm),
            if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 a₃ ha₃Q h.symm)]; rfl
        · rcases he with rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 p₂ hp2Q h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 p₂ hp2Q h.symm),
              if_neg (by rintro (h | h); exact h23 h.symm; exact hQ_ne_u3 p₂ hp2Q h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv03 h; exact hQ_ne_u3 p₀ hp0Q h.symm),
              if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 p₀ hp0Q h.symm),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 p₀ hp0Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 a₃ ha₃Q h; exact hp0_f.1 h.symm)]; rfl
        · rcases he with rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 q₁ hq1Q h.symm),
              if_neg (by rintro (h | h); exact h12 h.symm; exact hQ_ne_u2 q₁ hq1Q h.symm),
              if_neg (by rintro (h | h); exact h13 h.symm; exact hQ_ne_u3 q₁ hq1Q h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv03 h; exact hQ_ne_u3 q₀ hq0Q h.symm),
              if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 q₀ hq0Q h.symm),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 q₀ hq0Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 a₃ ha₃Q h; exact hq0_f.2.1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 p₀ hp0Q h; exact hq0_f.1 h.symm)]; rfl
        · rcases he with rfl | rfl | rfl
          · simp only [owner, hmp, true_or, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 r₁ hr1Q h.symm),
              if_neg (by rintro (h | h); exact h12 h.symm; exact hQ_ne_u2 r₁ hr1Q h.symm),
              if_neg (by rintro (h | h); exact h13 h.symm; exact hQ_ne_u3 r₁ hr1Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u1 q₁ hq1Q h; exact hr1_f.1 h.symm)]; rfl
          · simp only [owner, hmp, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 r₂ hr2Q h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 r₂ hr2Q h.symm),
              if_neg (by rintro (h | h); exact h23 h.symm; exact hQ_ne_u3 r₂ hr2Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u2 p₂ hp2Q h; exact hr2_f.1 h.symm)]; rfl
          · simp only [owner, hmp, true_or, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv03 h; exact hQ_ne_u3 r₀ hr0Q h.symm),
              if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 r₀ hr0Q h.symm),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 r₀ hr0Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 a₃ ha₃Q h; exact hr0_f.2.2.1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 p₀ hp0Q h; exact hr0_f.2.1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 q₀ hq0Q h; exact hr0_f.1 h.symm)]; rfl
      intro i j hij; rw [disjoint_left]; intro e hei hej
      exact hij ((hown i e hei).symm.trans (hown j e hej))
    have hdeg_nonQ : ∀ v, v ∉ Q → deg (PSet L \ Absorbed N) v ≤ 4 := by
      intro v hv
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
      by_cases hv0 : v = v₀
      · subst v
        let S7 : Space := {({v₀, u₃} : Block), ({v₀, u₂} : Block), ({v₀, u₁} : Block), ({v₀, a₃} : Block), ({v₀, p₀} : Block), ({v₀, q₀} : Block), ({v₀, r₀} : Block)}
        have h7 : S7.card = 7 := by
          have pne := fun {x y : Point} (hx : x ≠ v₀) (hy : y ≠ v₀) (hxy : x ≠ y) =>
            pair_ne_of_left_eq hx hy hxy
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv03 hv02 h23.symm, pne hv03 hv01 h13.symm, pne hv03 (hQ_ne_v0 a₃ ha₃Q) (hQ_ne_u3 a₃ ha₃Q).symm, pne hv03 (hQ_ne_v0 p₀ hp0Q) (hQ_ne_u3 p₀ hp0Q).symm, pne hv03 (hQ_ne_v0 q₀ hq0Q) (hQ_ne_u3 q₀ hq0Q).symm, pne hv03 (hQ_ne_v0 r₀ hr0Q) (hQ_ne_u3 r₀ hr0Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv02 hv01 h12.symm, pne hv02 (hQ_ne_v0 a₃ ha₃Q) (hQ_ne_u2 a₃ ha₃Q).symm, pne hv02 (hQ_ne_v0 p₀ hp0Q) (hQ_ne_u2 p₀ hp0Q).symm, pne hv02 (hQ_ne_v0 q₀ hq0Q) (hQ_ne_u2 q₀ hq0Q).symm, pne hv02 (hQ_ne_v0 r₀ hr0Q) (hQ_ne_u2 r₀ hr0Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv01 (hQ_ne_v0 a₃ ha₃Q) (hQ_ne_u1 a₃ ha₃Q).symm, pne hv01 (hQ_ne_v0 p₀ hp0Q) (hQ_ne_u1 p₀ hp0Q).symm, pne hv01 (hQ_ne_v0 q₀ hq0Q) (hQ_ne_u1 q₀ hq0Q).symm, pne hv01 (hQ_ne_v0 r₀ hr0Q) (hQ_ne_u1 r₀ hr0Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_v0 a₃ ha₃Q) (hQ_ne_v0 p₀ hp0Q) (Ne.symm hp0_f.1), pne (hQ_ne_v0 a₃ ha₃Q) (hQ_ne_v0 q₀ hq0Q) (Ne.symm hq0_f.2.1), pne (hQ_ne_v0 a₃ ha₃Q) (hQ_ne_v0 r₀ hr0Q) (Ne.symm hr0_f.2.2.1)⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_v0 p₀ hp0Q) (hQ_ne_v0 q₀ hq0Q) (Ne.symm hq0_f.1), pne (hQ_ne_v0 p₀ hp0Q) (hQ_ne_v0 r₀ hr0Q) (Ne.symm hr0_f.2.1)⟩),
            card_insert_of_notMem (by simp only [mem_singleton]; exact pne (hQ_ne_v0 q₀ hq0Q) (hQ_ne_v0 r₀ hr0Q) (Ne.symm hr0_f.1)),
            card_singleton]
        have hle := deg_sdiff_ge_of_edges hN_sub v₀ (E' := S7)
          (by intro e he; simp only [S7, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨4, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
          (by intro e he; simp only [S7, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        rw [h7] at hle; omega
      · have hvR : v ∈ R := by
          by_contra h; exact hv (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ v⟩, h⟩)
        simp only [R, mem_insert, mem_singleton] at hvR
        rcases hvR with h | h | h
        · subst v; let S5 : Space := {({u₁, u₂} : Block), ({u₁, u₃} : Block), ({v₀, u₁} : Block), ({u₁, q₁} : Block), ({u₁, r₁} : Block)}
          have h5 : S5.card = 5 := by
            have pne := fun {x y : Point} (hx : x ≠ u₁) (hy : y ≠ u₁) (hxy : x ≠ y) =>
              pair_ne_of_left_eq hx hy hxy
            have hvu : ∀ x : Point, x ≠ v₀ → ({u₁, x} : Block) ≠ {v₀, u₁} := fun x hx =>
              (pair_ne_of_disj_pt hv01.symm hx.symm).symm
            rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne h12.symm h13.symm h23, hvu u₂ hv02, pne h12.symm (hQ_ne_u1 q₁ hq1Q) (hQ_ne_u2 q₁ hq1Q).symm, pne h12.symm (hQ_ne_u1 r₁ hr1Q) (hQ_ne_u2 r₁ hr1Q).symm⟩),
              card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨hvu u₃ hv03, pne h13.symm (hQ_ne_u1 q₁ hq1Q) (hQ_ne_u3 q₁ hq1Q).symm, pne h13.symm (hQ_ne_u1 r₁ hr1Q) (hQ_ne_u3 r₁ hr1Q).symm⟩),
              card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨(hvu q₁ (hQ_ne_v0 q₁ hq1Q)).symm, (hvu r₁ (hQ_ne_v0 r₁ hr1Q)).symm⟩),
              card_insert_of_notMem (by simp only [mem_singleton]; exact pne (hQ_ne_u1 q₁ hq1Q) (hQ_ne_u1 r₁ hr1Q) (Ne.symm hr1_f.1)),
              card_singleton]
          have hle := deg_sdiff_ge_of_edges hN_sub u₁ (E' := S5)
            (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl
                · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
            (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl <;> simp)
          rw [h5] at hle; omega
        · subst v; let S5 : Space := {({u₁, u₂} : Block), ({v₀, u₂} : Block), ({u₂, u₃} : Block), ({u₂, p₂} : Block), ({u₂, r₂} : Block)}
          have h5 : S5.card = 5 := by
            have hmem2 : ∀ a b : Point, a ≠ u₂ → b ≠ u₂ → a ≠ b → ({u₂, a} : Block) ≠ {u₂, b} :=
              fun a b ha hb hab => pair_ne_of_left_eq ha hb hab
            have hne_l : ∀ x y : Point, x ≠ u₂ → x ≠ y → ({x, u₂} : Block) ≠ {u₂, y} := fun x y hx hxy =>
              pair_ne_of_disj_pt hx hxy
            rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pair_ne_of_disj_pt hv01 h12, hne_l u₁ u₃ h12 h13, hne_l u₁ p₂ h12 (hQ_ne_u1 p₂ hp2Q).symm, hne_l u₁ r₂ h12 (hQ_ne_u1 r₂ hr2Q).symm⟩),
              card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨hne_l v₀ u₃ hv02.symm hv03.symm, hne_l v₀ p₂ hv02.symm (hQ_ne_v0 p₂ hp2Q).symm, hne_l v₀ r₂ hv02.symm (hQ_ne_v0 r₂ hr2Q).symm⟩),
              card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨hmem2 u₃ p₂ h23.symm (hQ_ne_u2 p₂ hp2Q) (hQ_ne_u3 p₂ hp2Q).symm, hmem2 u₃ r₂ h23.symm (hQ_ne_u2 r₂ hr2Q) (hQ_ne_u3 r₂ hr2Q).symm⟩),
              card_insert_of_notMem (by simp only [mem_singleton]; exact hmem2 p₂ r₂ (hQ_ne_u2 p₂ hp2Q) (hQ_ne_u2 r₂ hr2Q) (Ne.symm hr2_f.1)),
              card_singleton]
          have hle := deg_sdiff_ge_of_edges hN_sub u₂ (E' := S5)
            (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl
                · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨4, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
            (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl <;> simp)
          rw [h5] at hle; omega
        · subst v; let S3 : Space := {({v₀, u₃} : Block), ({u₁, u₃} : Block), ({u₂, u₃} : Block)}
          have h3 : S3.card = 3 := by
            rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨pair_ne_of_disj_pt hv01.symm hv03.symm, pair_ne_of_disj_pt hv02.symm hv03.symm⟩),
              card_insert_of_notMem (by simp only [mem_singleton]; exact pair_ne_of_disj_pt h12 h13),
              card_singleton]
          have hle := deg_sdiff_ge_of_edges hN_sub u₃ (E' := S3)
            (by intro e he; simp only [S3, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl
                · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩)
            (by intro e he; simp only [S3, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl <;> simp)
          rw [h3] at hle; omega
    have hdeg_le5 : ∀ v, deg (PSet L \ Absorbed N) v ≤ 5 := by
      intro v
      by_cases hvQ : v ∈ Q
      · have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
        have h3 : 3 ≤ deg (TSet L) v := (hdegQ v hvQ).symm.le.trans (card_le_card (filter_subset_filter _ hTQ_sub))
        have hle : deg (PSet L \ Absorbed N) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
        omega
      · exact (hdeg_nonQ v hvQ).trans (by decide)
    exact color_of_simple_seed hsize (by decide) hc_prop
      (Compatible.mk hN_sub hN_match hN_avoid hN_unique) hdeg_le5
      (fun B hB hne => forest_of_eight_on_eight_sub hlin hmax hTQ_sub sdiff_subset hQ8 hTQ_inQ hdegQ
        (fun x hx => by
          by_contra hnotQ
          have hx5 : deg (PSet L \ Absorbed N) x = 5 := (mem_filter.mp (hB hx)).2
          have := hdeg_nonQ x hnotQ; omega) hne)

set_option maxHeartbeats 800000 in
/-- Solver for `12 ≤ m ≤ 13`, `u₁, u₂` of triple degree `1`, and `11` triples inside `Q = V11 \ {u₁, u₂}`. -/
private lemma solve_n3_eq_11_on_9 {L : Space} {v₀ u₁ u₂ : Point}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (hv₀ : ∀ a ∈ L, v₀ ∈ a → a.card = 2)
    (hm12 : 12 ≤ (TSet L).card) (hm13 : (TSet L).card ≤ 13)
    (hu1 : u₁ ∈ V11 v₀) (hu2 : u₂ ∈ V11 v₀) (h12 : u₁ ≠ u₂)
    (hd1 : deg (TSet L) u₁ = 1) (hd2 : deg (TSet L) u₂ = 1)
    (hTQ : ((TSet L).filter fun t => t ⊆ V11 v₀ \ {u₁, u₂}).card = 11) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let U : Block := {u₁, u₂}
  let Q : Block := V11 v₀ \ U
  let TQ : Space := (TSet L).filter fun t => t ⊆ Q
  have hv01 : u₁ ≠ v₀ := (mem_erase.mp hu1).1
  have hv02 : u₂ ≠ v₀ := (mem_erase.mp hu2).1
  have hd0 : deg (TSet L) v₀ = 0 := by
    rw [deg, card_eq_zero, filter_eq_empty_iff]
    intro a ha hmem; have := hv₀ a (mem_filter.mp ha).1 hmem; have := triple_card_eq3 hmax ha; omega
  have hU_sub : U ⊆ V11 v₀ := by
    intro x hx; simp only [U, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  have hQ9 : Q.card = 9 := by
    rw [card_sdiff_of_subset hU_sub, card_pair h12]; dsimp only [V11]
    rw [card_erase_of_mem (mem_univ v₀), card_univ, Fintype.card_fin]
  have hTQ_sub : TQ ⊆ TSet L := filter_subset _ _
  have hTQ_3 : ∀ a ∈ TQ, a.card = 3 := fun a ha => triple_card_eq3 hmax (hTQ_sub ha)
  have hTQ_lin : Linear TQ := fun a ha b hb =>
    hlin a (mem_filter.mp (hTQ_sub ha)).1 b (mem_filter.mp (hTQ_sub hb)).1
  have hTQ_inQ : ∀ a ∈ TQ, a ⊆ Q := fun a ha => (mem_filter.mp ha).2
  have hQ_ne_v0 : ∀ q ∈ Q, q ≠ v₀ := fun q hq => (mem_erase.mp (mem_sdiff.mp hq).1).1
  have hQ_ne_u1 : ∀ q ∈ Q, q ≠ u₁ := fun q hq h => (mem_sdiff.mp hq).2 (by simp [U, h])
  have hQ_ne_u2 : ∀ q ∈ Q, q ≠ u₂ := fun q hq h => (mem_sdiff.mp hq).2 (by simp [U, h])
  -- Degree analysis in TQ on Q (11 triples on 9 points => missing triangle B)
  have hdeg_le4 : ∀ q ∈ Q, deg TQ q ≤ 4 := by
    intro q hq
    have hdisj : ((TQ.filter fun a => q ∈ a) : Set Block).PairwiseDisjoint (fun a => a.erase q) := by
      intro a ha b hb hab; change Disjoint (a.erase q) (b.erase q); rw [disjoint_left]; intro x hxa hxb
      have hsub : ({q, x} : Block) ⊆ a ∩ b := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩
      have h2 : 2 ≤ (a ∩ b).card := (card_pair (Ne.symm (mem_erase.mp hxa).1)) ▸ card_le_card hsub
      have := hTQ_lin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab; omega
    have hsub_er : (TQ.filter fun a => q ∈ a).biUnion (fun a => a.erase q) ⊆ Q.erase q := by
      intro x hx; obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxa).1, hTQ_inQ a (mem_filter.mp ha).1 (mem_erase.mp hxa).2⟩
    have hc : ((TQ.filter fun a => q ∈ a).biUnion (fun a => a.erase q)).card = 2 * deg TQ q := by
      rw [card_biUnion hdisj, sum_congr rfl fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2, hTQ_3 a (mem_filter.mp ha).1],
        sum_const, smul_eq_mul, Nat.mul_comm]
    have hle := card_le_card hsub_er; rw [hc, card_erase_of_mem hq, hQ9] at hle; omega
  have hsum_deg : ∑ q ∈ Q, deg TQ q = 33 := by
    have h1 : ∑ q ∈ Q, deg TQ q = ∑ a ∈ TQ, a.card := by
      simp_rw [deg, card_filter, sum_comm (s := Q) (t := TQ)]
      refine sum_congr rfl fun a ha => ?_
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hTQ_inQ a ha)]
    rw [h1, sum_congr rfl fun a ha => hTQ_3 a ha, sum_const, smul_eq_mul, hTQ]
  let B : Block := Q.filter fun q => deg TQ q < 4
  have hB_sub : B ⊆ Q := filter_subset _ _
  have hsum_def : ∑ q ∈ B, (4 - deg TQ q) = 3 := by
    have h1 : ∑ q ∈ Q, (4 - deg TQ q) = 3 := by
      have hadd : ∑ q ∈ Q, ((4 - deg TQ q) + deg TQ q) = ∑ q ∈ Q, 4 :=
        sum_congr rfl fun q hq => Nat.sub_add_cancel (hdeg_le4 q hq)
      rw [sum_add_distrib, hsum_deg, sum_const, smul_eq_mul, hQ9] at hadd; omega
    have h2 : ∑ q ∈ Q, (4 - deg TQ q) = ∑ q ∈ B, (4 - deg TQ q) := by
      rw [← sum_filter_add_sum_filter_not Q (fun q => deg TQ q < 4)]
      have hz : ∑ q ∈ Q.filter (fun q => ¬ deg TQ q < 4), (4 - deg TQ q) = 0 :=
        sum_eq_zero fun q hq => by have := (mem_filter.mp hq).2; omega
      rw [hz, Nat.add_zero]
    exact h2.symm.trans h1
  have hB_le3 : B.card ≤ 3 := by
    calc B.card = ∑ _q ∈ B, 1 := by simp
      _ ≤ ∑ q ∈ B, (4 - deg TQ q) := sum_le_sum fun q hq => by have := (mem_filter.mp hq).2; omega
      _ = 3 := hsum_def
  -- Any q ∈ Q with deg TQ q = 4 shares a triple of TQ with every other point of Q
  have hcov_deg4 : ∀ q ∈ Q, deg TQ q = 4 → ∀ r ∈ Q, r ≠ q → ∃ a ∈ TQ, q ∈ a ∧ r ∈ a := by
    intro q hq h4 r hr hrq
    have hdisj : ((TQ.filter fun a => q ∈ a) : Set Block).PairwiseDisjoint (fun a => a.erase q) := by
      intro a ha b hb hab; change Disjoint (a.erase q) (b.erase q); rw [disjoint_left]; intro x hxa hxb
      have hsub : ({q, x} : Block) ⊆ a ∩ b := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩
      have h2 : 2 ≤ (a ∩ b).card := (card_pair (Ne.symm (mem_erase.mp hxa).1)) ▸ card_le_card hsub
      have := hTQ_lin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab; omega
    have hsub_er : (TQ.filter fun a => q ∈ a).biUnion (fun a => a.erase q) ⊆ Q.erase q := by
      intro x hx; obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxa).1, hTQ_inQ a (mem_filter.mp ha).1 (mem_erase.mp hxa).2⟩
    have hc : ((TQ.filter fun a => q ∈ a).biUnion (fun a => a.erase q)).card = 8 := by
      rw [card_biUnion hdisj, sum_congr rfl fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2, hTQ_3 a (mem_filter.mp ha).1],
        sum_const, smul_eq_mul, show (TQ.filter fun a => q ∈ a).card = 4 from h4]
    have heq : (TQ.filter fun a => q ∈ a).biUnion (fun a => a.erase q) = Q.erase q :=
      eq_of_subset_of_card_le hsub_er (by rw [hc, card_erase_of_mem hq, hQ9])
    have hr_mem : r ∈ (TQ.filter fun a => q ∈ a).biUnion (fun a => a.erase q) := heq ▸ mem_erase.mpr ⟨hrq, hr⟩
    obtain ⟨a, ha, hra⟩ := mem_biUnion.mp hr_mem
    exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2, (mem_erase.mp hra).2⟩
  -- For every q ∈ B, deg TQ q = 3 and B.card = 3 and no pair of B lies in TQ
  have hB_deg3 : ∀ q ∈ B, deg TQ q = 3 := by
    intro q hq
    have hqQ := hB_sub hq
    have hlt4 := (mem_filter.mp hq).2
    by_contra hne3
    have hle2 : deg TQ q ≤ 2 := by omega
    let cov := (TQ.filter fun a => q ∈ a).biUnion fun a => a.erase q
    have hcov_le : cov.card ≤ 4 := by
      calc cov.card ≤ ∑ a ∈ TQ.filter fun a => q ∈ a, (a.erase q).card := card_biUnion_le
        _ = ∑ _a ∈ TQ.filter fun a => q ∈ a, 2 := sum_congr rfl fun a ha => by
              rw [card_erase_of_mem (mem_filter.mp ha).2, hTQ_3 a (mem_filter.mp ha).1]
        _ = deg TQ q * 2 := by simp [deg]
        _ ≤ 4 := by omega
    have hcov_sub : cov ⊆ Q.erase q := by
      intro x hx; obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxa).1, hTQ_inQ a (mem_filter.mp ha).1 (mem_erase.mp hxa).2⟩
    have huncov_sub : (Q.erase q) \ cov ⊆ B := by
      intro r hr
      obtain ⟨hrer, hrnc⟩ := mem_sdiff.mp hr
      obtain ⟨hrq, hrQ⟩ := mem_erase.mp hrer
      refine mem_filter.mpr ⟨hrQ, ?_⟩
      by_contra hge4
      have hr4 : deg TQ r = 4 := by have := hdeg_le4 r hrQ; omega
      obtain ⟨a, haTQ, hra, hqa⟩ := hcov_deg4 r hrQ hr4 q hqQ hrq.symm
      exact hrnc (mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨haTQ, hqa⟩, mem_erase.mpr ⟨hrq, hra⟩⟩)
    have hcard_un : 4 ≤ ((Q.erase q) \ cov).card := by
      rw [card_sdiff_of_subset hcov_sub, card_erase_of_mem hqQ, hQ9]; omega
    have := card_le_card huncov_sub; omega
  have hB3 : B.card = 3 := by
    have h1 : ∑ q ∈ B, (4 - deg TQ q) = B.card := by
      rw [sum_congr rfl fun q hq => by rw [hB_deg3 q hq], sum_const, smul_eq_mul]; omega
    omega
  have hB_no_pair : ∀ a ∈ TQ, (B ∩ a).card ≤ 1 := by
    intro a haTQ
    by_contra hgt
    have hge2 : 2 ≤ (B ∩ a).card := by omega
    obtain ⟨q, hq, r, hr, hqr⟩ := one_lt_card.mp (by omega : 1 < (B ∩ a).card)
    have hqB := (mem_inter.mp hq).1; have hqa := (mem_inter.mp hq).2
    have hrB := (mem_inter.mp hr).1; have hra := (mem_inter.mp hr).2
    let cov := (TQ.filter fun t => q ∈ t).biUnion fun t => t.erase q
    have hdisj : ((TQ.filter fun t => q ∈ t) : Set Block).PairwiseDisjoint (fun t => t.erase q) := by
      intro t1 h1 t2 h2 h12'; change Disjoint (t1.erase q) (t2.erase q); rw [disjoint_left]; intro x hx1 hx2
      have hsub : ({q, x} : Block) ⊆ t1 ∩ t2 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩
      have h2' : 2 ≤ (t1 ∩ t2).card := (card_pair (Ne.symm (mem_erase.mp hx1).1)) ▸ card_le_card hsub
      have := hTQ_lin t1 (mem_filter.mp h1).1 t2 (mem_filter.mp h2).1 h12'; omega
    have hcov_card : cov.card = 6 := by
      rw [card_biUnion hdisj, sum_congr rfl fun t ht => by rw [card_erase_of_mem (mem_filter.mp ht).2, hTQ_3 t (mem_filter.mp ht).1],
        sum_const, smul_eq_mul, show (TQ.filter fun t => q ∈ t).card = 3 from hB_deg3 q hqB]
    have hcov_sub : cov ⊆ Q.erase q := by
      intro x hx; obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxt).1, hTQ_inQ t (mem_filter.mp ht).1 (mem_erase.mp hxt).2⟩
    have huncov_sub : (Q.erase q) \ cov ⊆ (B.erase q).erase r := by
      intro x hx
      obtain ⟨hxer, hxnc⟩ := mem_sdiff.mp hx
      obtain ⟨hxq, hxQ⟩ := mem_erase.mp hxer
      have hxB : x ∈ B := by
        refine mem_filter.mpr ⟨hxQ, ?_⟩
        by_contra hge4
        have hx4 : deg TQ x = 4 := by have := hdeg_le4 x hxQ; omega
        obtain ⟨t, htTQ, hxt, hqt⟩ := hcov_deg4 x hxQ hx4 q (hB_sub hqB) hxq.symm
        exact hxnc (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨htTQ, hqt⟩, mem_erase.mpr ⟨hxq, hxt⟩⟩)
      refine mem_erase.mpr ⟨fun hxr => hxnc ?_, mem_erase.mpr ⟨hxq, hxB⟩⟩
      exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨haTQ, hqa⟩, mem_erase.mpr ⟨hxq, hxr ▸ hra⟩⟩
    have hle := card_le_card huncov_sub
    rw [card_sdiff_of_subset hcov_sub, card_erase_of_mem (hB_sub hqB), hQ9, hcov_card,
      card_erase_of_mem (mem_erase.mpr ⟨hqr.symm, hrB⟩), card_erase_of_mem hqB, hB3] at hle
    omega
  have hB_notTQ : B ∉ TQ := fun hBmem => by
    have := hB_no_pair B hBmem; rw [inter_self, hB3] at this; omega
  -- Apply ag23_four_classes to H = insert B TQ and arrange B ∈ P 0
  let H : Space := insert B TQ
  have hH12 : H.card = 12 := by rw [card_insert_of_notMem hB_notTQ, hTQ]
  have hH3 : ∀ a ∈ H, a.card = 3 := fun a ha => by
    rcases mem_insert.mp ha with rfl | ha' ; exact hB3; exact hTQ_3 a ha'
  have hHlin : Linear H := by
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact hB_no_pair b hb'
    · rw [inter_comm]; exact hB_no_pair a ha'
    · exact hTQ_lin a ha' b hb' hab
  have hHbi_sub : H.biUnion id ⊆ Q := by
    intro x hx; obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
    rcases mem_insert.mp ha with rfl | ha'; exact hB_sub hxa; exact hTQ_inQ a ha' hxa
  obtain ⟨hW9, _, _, P0, hP0sub, hP0card, hP0disj, hP0bi, hP0pair, hP0un⟩ :=
    ag23_four_classes hH12 hH3 hHlin ((card_le_card hHbi_sub).trans hQ9.le)
  have hW_eq_Q : H.biUnion id = Q := eq_of_subset_of_card_le hHbi_sub (by rw [hW9, hQ9])
  have hBinP0 : ∃ i0 : Fin 4, B ∈ P0 i0 := by
    have hm : B ∈ (univ : Finset (Fin 4)).biUnion P0 := hP0un.symm ▸ mem_insert_self B TQ
    obtain ⟨i0, _, hi0⟩ := mem_biUnion.mp hm; exact ⟨i0, hi0⟩
  obtain ⟨i0, hi0B⟩ := hBinP0
  let swap0 : Fin 4 → Fin 4 := Equiv.swap 0 i0
  let P : Fin 4 → Space := fun i => P0 (swap0 i)
  have hPsub : ∀ i, P i ⊆ H := fun i => hP0sub (swap0 i)
  have hPcard : ∀ i, (P i).card = 3 := fun i => hP0card (swap0 i)
  have hPdisj : ∀ i, ∀ a ∈ P i, ∀ b ∈ P i, a ≠ b → Disjoint a b := fun i => hP0disj (swap0 i)
  have hPbi : ∀ i, (P i).biUnion id = Q := fun i => (hP0bi (swap0 i)).trans hW_eq_Q
  have hPpair : ∀ i j, i ≠ j → Disjoint (P i) (P j) := fun i j hij =>
    hP0pair (swap0 i) (swap0 j) (fun h => hij ((Equiv.swap 0 i0).injective h))
  have hPun : (univ : Finset (Fin 4)).biUnion P = H := by
    ext a; simp only [mem_biUnion, mem_univ, true_and, P]
    rw [← hP0un]; simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨swap0 i, hi⟩, fun ⟨j, hj⟩ => ⟨swap0 j, by simpa [swap0] using hj⟩⟩
  have hBP0 : B ∈ P 0 := by simpa [P, swap0] using hi0B
  -- Every a ∈ P i (i ≠ 0) is in TQ and meets B in exactly 1 point
  have hPi_TQ : ∀ i : Fin 4, i ≠ 0 → P i ⊆ TQ := by
    intro i hi a ha
    have haH := hPsub i ha
    rcases mem_insert.mp haH with rfl | ha'
    · exact absurd (disjoint_left.mp (hPpair i 0 hi) ha hBP0) id
    · exact ha'
  have hP0er_TQ : (P 0).erase B ⊆ TQ := by
    intro a ha; obtain ⟨hne, ha0⟩ := mem_erase.mp ha
    exact (mem_insert.mp (hPsub 0 ha0)).resolve_left hne
  have hPi_inter_B : ∀ i : Fin 4, i ≠ 0 → ∀ a ∈ P i, (a ∩ B).card = 1 := by
    intro i hi a ha
    have hsum : ∑ t ∈ P i, (t ∩ B).card = 3 := by
      have hdisj : ((P i) : Set Block).PairwiseDisjoint (fun t => t ∩ B) := fun t1 h1 t2 h2 h12' =>
        (hPdisj i t1 h1 t2 h2 h12').mono inter_subset_left inter_subset_left
      have hun : (P i).biUnion (fun t => t ∩ B) = B := by
        ext x; simp only [mem_biUnion, mem_inter]
        constructor
        · rintro ⟨_, _, _, hxB⟩; exact hxB
        · intro hxB
          have hxQ : x ∈ (P i).biUnion id := (hPbi i).symm ▸ hB_sub hxB
          obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hxQ; exact ⟨t, ht, hxt, hxB⟩
      rw [← card_biUnion hdisj, hun, hB3]
    have hle1 : ∀ t ∈ P i, (t ∩ B).card ≤ 1 := fun t ht => by
      rw [inter_comm]; exact hB_no_pair t (hPi_TQ i hi ht)
    by_contra hne1
    have hz : (a ∩ B).card = 0 := by have := hle1 a ha; omega
    have hsp := add_sum_erase (P i) (fun t => (t ∩ B).card) ha
    have her : ∑ t ∈ (P i).erase a, (t ∩ B).card ≤ 2 := by
      calc ∑ t ∈ (P i).erase a, (t ∩ B).card ≤ ∑ _t ∈ (P i).erase a, 1 :=
            sum_le_sum fun t ht => hle1 t (mem_of_mem_erase ht)
        _ = ((P i).erase a).card := by simp
        _ = 2 := by rw [card_erase_of_mem ha, hPcard i]
    omega
  -- Unique triples containing u₁, u₂
  obtain ⟨t₁, ht1_eq⟩ := card_eq_one.mp hd1
  have ht1_mem : t₁ ∈ (TSet L).filter fun t => u₁ ∈ t := by rw [ht1_eq]; exact mem_singleton_self _
  obtain ⟨ht1T, hu1t1⟩ := mem_filter.mp ht1_mem
  obtain ⟨t₂, ht2_eq⟩ := card_eq_one.mp hd2
  have ht2_mem : t₂ ∈ (TSet L).filter fun t => u₂ ∈ t := by rw [ht2_eq]; exact mem_singleton_self _
  obtain ⟨ht2T, hu2t2⟩ := mem_filter.mp ht2_mem
  have ht1_notQ : t₁ ∉ TQ := fun h => (mem_sdiff.mp (hTQ_inQ t₁ h hu1t1)).2 (by simp [U])
  have ht2_notQ : t₂ ∉ TQ := fun h => (mem_sdiff.mp (hTQ_inQ t₂ h hu2t2)).2 (by simp [U])
  have hp_u1Q : ∀ q ∈ Q, q ∉ t₁ → ({u₁, q} : Block) ∈ PSet L := fun q hq hqt1 =>
    pair_mem_of_not_in_triple hsize hlin hcov (hQ_ne_u1 q hq).symm fun a ha hsub =>
      hqt1 ((mem_singleton.mp (ht1_eq ▸ mem_filter.mpr ⟨ha, hsub (by simp)⟩)) ▸ hsub (by simp))
  have hp_u2Q : ∀ q ∈ Q, q ∉ t₂ → ({u₂, q} : Block) ∈ PSet L := fun q hq hqt2 =>
    pair_mem_of_not_in_triple hsize hlin hcov (hQ_ne_u2 q hq).symm fun a ha hsub =>
      hqt2 ((mem_singleton.mp (ht2_eq ▸ mem_filter.mpr ⟨ha, hsub (by simp)⟩)) ▸ hsub (by simp))
  have hQ_notB_deg4 : ∀ q ∈ Q, q ∉ B → deg (TSet L) q ≥ 4 := fun q hq hqB => by
    have h4 : 4 ≤ deg TQ q := by by_contra h; exact hqB (mem_filter.mpr ⟨hq, by omega⟩)
    exact h4.trans (card_le_card (filter_subset_filter _ hTQ_sub))
  have hTQ_split : ∀ a ∈ TQ, a ∈ (P 0).erase B ∨ a ∈ P 1 ∨ a ∈ P 2 ∨ a ∈ P 3 := by
    intro a ha
    have haH : a ∈ (univ : Finset (Fin 4)).biUnion P := hPun.symm ▸ mem_insert_of_mem ha
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp haH
    fin_cases i
    · exact Or.inl (mem_erase.mpr ⟨fun h => hB_notTQ (h ▸ ha), hi⟩)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  -- Split on m = 12 vs m = 13
  by_cases hm_eq12 : (TSet L).card = 12
  · -- m = 12: TSet L = insert t₁ TQ, so t₁ = t₂ = {u₁, u₂, w}
    have hT_eq : TSet L = insert t₁ TQ := by
      symm; exact eq_of_subset_of_card_le (insert_subset ht1T hTQ_sub)
        (by rw [card_insert_of_notMem ht1_notQ, hTQ, hm_eq12])
    have ht2_eq1 : t₂ = t₁ := by
      have hm : t₂ ∈ insert t₁ TQ := hT_eq ▸ ht2T
      exact (mem_insert.mp hm).resolve_right ht2_notQ
    have hu2t1 : u₂ ∈ t₁ := ht2_eq1 ▸ hu2t2
    have hcard_w : ((t₁.erase u₁).erase u₂).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hu2t1⟩), card_erase_of_mem hu1t1, triple_card_eq3 hmax ht1T]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hcard_w
    have hw_mem : w ∈ (t₁.erase u₁).erase u₂ := by rw [hw_eq]; exact mem_singleton_self w
    have hwu2 : w ≠ u₂ := (mem_erase.mp hw_mem).1
    have hwu1 : w ≠ u₁ := (mem_erase.mp (mem_erase.mp hw_mem).2).1
    have hwt1 : w ∈ t₁ := (mem_erase.mp (mem_erase.mp hw_mem).2).2
    have hwQ : w ∈ Q := by
      have hwv0 : w ≠ v₀ := fun h => by
        subst h; have := hv₀ t₁ (mem_filter.mp ht1T).1 hwt1; have := triple_card_eq3 hmax ht1T; omega
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwv0, mem_univ w⟩, by simp [U, hwu1, hwu2]⟩
    have ht1_eq3 : t₁ = {u₁, u₂, w} := by
      symm; exact eq_of_subset_of_card_le
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
        (by rw [triple_card_eq3 hmax ht1T, card_insert_of_notMem (by simp [h12, hwu1.symm]), card_pair hwu2.symm])
    -- Pick L₁ ∈ P 2 with w ∉ L₁ and M₁ ∈ P 3 with w ∉ M₁
    have hex_avoid_w : ∀ i : Fin 4, ∃ a ∈ P i, w ∉ a := by
      intro i
      by_contra h; push Not at h
      obtain ⟨a1, ha1, a2, ha2, hne⟩ := one_lt_card.mp (by rw [hPcard i]; decide : 1 < (P i).card)
      exact disjoint_left.mp (hPdisj i a1 ha1 a2 ha2 hne) (h a1 ha1) (h a2 ha2)
    obtain ⟨L₁, hL1P2, hwL1⟩ := hex_avoid_w 2
    obtain ⟨M₁, hM1P3, hwM1⟩ := hex_avoid_w 3
    have hL1_card : L₁.card = 3 := hH3 L₁ (hPsub 2 hL1P2)
    have hM1_card : M₁.card = 3 := hH3 M₁ (hPsub 3 hM1P3)
    have hL1_subQ : L₁ ⊆ Q := hTQ_inQ L₁ (hPi_TQ 2 (by decide) hL1P2)
    have hM1_subQ : M₁ ⊆ Q := hTQ_inQ M₁ (hPi_TQ 3 (by decide) hM1P3)
    obtain ⟨p3, hp3_eq⟩ := card_eq_one.mp (hPi_inter_B 2 (by decide) L₁ hL1P2)
    have hp3_mem : p3 ∈ L₁ ∩ B := by rw [hp3_eq]; exact mem_singleton_self p3
    have hp3L1 : p3 ∈ L₁ := (mem_inter.mp hp3_mem).1
    have hp3B : p3 ∈ B := (mem_inter.mp hp3_mem).2
    obtain ⟨p1, p2, hp12, hp12_eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem hp3L1, hL1_card] : (L₁.erase p3).card = 2)
    have hp1_er : p1 ∈ L₁.erase p3 := by rw [hp12_eq]; simp
    have hp2_er : p2 ∈ L₁.erase p3 := by rw [hp12_eq]; simp
    have hp13 : p1 ≠ p3 := (mem_erase.mp hp1_er).1
    have hp23 : p2 ≠ p3 := (mem_erase.mp hp2_er).1
    have hp1L1 : p1 ∈ L₁ := (mem_erase.mp hp1_er).2
    have hp2L1 : p2 ∈ L₁ := (mem_erase.mp hp2_er).2
    have hL1M1_le1 : (L₁ ∩ M₁).card ≤ 1 :=
      hHlin L₁ (hPsub 2 hL1P2) M₁ (hPsub 3 hM1P3) fun h =>
        disjoint_left.mp (hPpair 2 3 (by decide)) hL1P2 (h ▸ hM1P3)
    obtain ⟨q1, q2, q3, hq1M1, hq2M1, hq3M1, hq12, hq13, hq23, hqp1, hqp2, hqp3⟩ :=
      pick_three_from_three hM1_card hp12 hp13 hp23 (fun hp1M1 => ⟨fun hp2M1 => by
        have h2 : 2 ≤ (L₁ ∩ M₁).card := (card_pair hp12) ▸ card_le_card (by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩)
        omega, fun hp3M1 => by
        have h2 : 2 ≤ (L₁ ∩ M₁).card := (card_pair hp13) ▸ card_le_card (by
          intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩)
        omega⟩)
    -- Pick r1, r2, r3 ∈ Q \ L₁ (card 6), s1, s2, s3 ∈ Q \ M₁ (card 6), t3 ∈ Q \ {w} (card 8)
    have hQL1_6 : (Q \ L₁).card = 6 := by rw [card_sdiff_of_subset hL1_subQ, hQ9, hL1_card]
    have hQM1_6 : (Q \ M₁).card = 6 := by rw [card_sdiff_of_subset hM1_subQ, hQ9, hM1_card]
    obtain ⟨r1, hr1_m, hr1_av⟩ := exists_distinct_avoid (s := Q \ L₁) (forb := {w, q1})
      (by rw [hQL1_6]; exact (card_insert_le _ _).trans_lt (by simp))
    obtain ⟨r2, hr2_m, hr2_av⟩ := exists_distinct_avoid (s := Q \ L₁) (forb := {w, q2, r1})
      (by rw [hQL1_6]; exact (card_insert_le _ _).trans_lt ((Nat.add_le_add_right (card_insert_le _ _) 1).trans_lt (by simp)))
    obtain ⟨r3, hr3_m, hr3_av⟩ := exists_distinct_avoid (s := Q \ L₁) (forb := {q3, r1, r2})
      (by rw [hQL1_6]; exact (card_insert_le _ _).trans_lt ((Nat.add_le_add_right (card_insert_le _ _) 1).trans_lt (by simp)))
    obtain ⟨s1, hs1_m, hs1_av⟩ := exists_distinct_avoid (s := Q \ M₁) (forb := {w, p1, r1})
      (by rw [hQM1_6]; exact (card_insert_le _ _).trans_lt ((Nat.add_le_add_right (card_insert_le _ _) 1).trans_lt (by simp)))
    obtain ⟨s2, hs2_m, hs2_av⟩ := exists_distinct_avoid (s := Q \ M₁) (forb := {w, p2, r2, s1})
      (by rw [hQM1_6]; exact (card_insert_le _ _).trans_lt ((Nat.add_le_add_right (card_insert_le _ _) 1).trans_lt
        ((Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1).trans_lt (by simp))))
    obtain ⟨s3, hs3_m, hs3_av⟩ := exists_distinct_avoid (s := Q \ M₁) (forb := {p3, r3, s1, s2})
      (by rw [hQM1_6]; exact (card_insert_le _ _).trans_lt ((Nat.add_le_add_right (card_insert_le _ _) 1).trans_lt
        ((Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1).trans_lt (by simp))))
    obtain ⟨t3, ht3_m, ht3_av⟩ := exists_distinct_avoid (s := Q.erase w) (forb := {p3, q3, r3, s3})
      (by rw [card_erase_of_mem hwQ, hQ9]; exact (card_insert_le _ _).trans_lt ((Nat.add_le_add_right (card_insert_le _ _) 1).trans_lt
        ((Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1).trans_lt (by simp))))
    simp only [mem_insert, mem_singleton, not_or] at hr1_av hr2_av hr3_av hs1_av hs2_av hs3_av ht3_av
    have hp1Q := hL1_subQ hp1L1; have hp2Q := hL1_subQ hp2L1; have hp3Q := hL1_subQ hp3L1
    have hq1Q := hM1_subQ hq1M1; have hq2Q := hM1_subQ hq2M1; have hq3Q := hM1_subQ hq3M1
    have hr1Q := (mem_sdiff.mp hr1_m).1; have hr2Q := (mem_sdiff.mp hr2_m).1; have hr3Q := (mem_sdiff.mp hr3_m).1
    have hs1Q := (mem_sdiff.mp hs1_m).1; have hs2Q := (mem_sdiff.mp hs2_m).1; have hs3Q := (mem_sdiff.mp hs3_m).1
    have ht3Q := (mem_erase.mp ht3_m).2
    have hne_L1 : ∀ x ∈ Q \ L₁, ∀ y ∈ L₁, x ≠ y := fun x hx y hy h => (mem_sdiff.mp hx).2 (h ▸ hy)
    have hne_M1 : ∀ x ∈ Q \ M₁, ∀ y ∈ M₁, x ≠ y := fun x hx y hy h => (mem_sdiff.mp hx).2 (h ▸ hy)
    have hnot_t1 : ∀ x ∈ Q, x ≠ w → x ∉ t₁ := fun x hx hxw hxt1 => by
      rw [ht1_eq3] at hxt1; simp only [mem_insert, mem_singleton] at hxt1
      rcases hxt1 with rfl | rfl | rfl
      · exact hQ_ne_u1 x hx rfl
      · exact hQ_ne_u2 x hx rfl
      · exact hxw rfl
    -- Coloring c
    let c : ↑(TSet L) → Fin 7 := fun A =>
      if A.1 ∈ (P 0).erase B then 0 else if A.1 ∈ P 1 then 1
      else if A.1 ∈ (P 2).erase L₁ then 2 else if A.1 ∈ (P 3).erase M₁ then 3
      else if A.1 = t₁ then 4 else if A.1 = L₁ then 5 else 6
    have hc_mem : ∀ A : ↑(TSet L),
        (c A = 0 → A.1 ∈ (P 0).erase B) ∧ (c A = 1 → A.1 ∈ P 1) ∧
        (c A = 2 → A.1 ∈ (P 2).erase L₁) ∧ (c A = 3 → A.1 ∈ (P 3).erase M₁) ∧
        (c A = 4 → A.1 = t₁) ∧ (c A = 5 → A.1 = L₁) ∧ (c A = 6 → A.1 = M₁) := by
      intro A; simp only [c]
      by_cases h0 : A.1 ∈ (P 0).erase B
      · rw [if_pos h0]; exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h0]
      by_cases h1 : A.1 ∈ P 1
      · rw [if_pos h1]; exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h1]
      by_cases h2 : A.1 ∈ (P 2).erase L₁
      · rw [if_pos h2]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h2]
      by_cases h3 : A.1 ∈ (P 3).erase M₁
      · rw [if_pos h3]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h3, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h3]
      by_cases h4 : A.1 = t₁
      · rw [if_pos h4]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h4, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h4]
      by_cases h5 : A.1 = L₁
      · rw [if_pos h5]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h5, fun h => absurd h (by decide)⟩
      rw [if_neg h5]
      refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
      have hm : A.1 ∈ insert t₁ TQ := hT_eq ▸ A.2
      have hAQ : A.1 ∈ TQ := (mem_insert.mp hm).resolve_left h4
      rcases hTQ_split A.1 hAQ with p0 | p1 | p2 | p3
      · exact absurd p0 h0
      · exact absurd p1 h1
      · exact absurd (mem_erase.mpr ⟨h5, p2⟩) h2
      · by_contra hneM; exact h3 (mem_erase.mpr ⟨hneM, p3⟩)
    have hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
      intro A B hAB ⟨x, hx⟩ hc
      have hAB' : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
      have hdisj : Disjoint A.1 B.1 → False := fun hd => disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
      have hA := hc_mem A; have hB := hc_mem B
      generalize hci : c A = ci; fin_cases ci
      · exact hdisj (hPdisj 0 _ (mem_of_mem_erase (hA.1 hci)) _ (mem_of_mem_erase (hB.1 (hc.symm.trans hci))) hAB')
      · exact hdisj (hPdisj 1 _ (hA.2.1 hci) _ (hB.2.1 (hc.symm.trans hci)) hAB')
      · exact hdisj (hPdisj 2 _ (mem_of_mem_erase (hA.2.2.1 hci)) _ (mem_of_mem_erase (hB.2.2.1 (hc.symm.trans hci))) hAB')
      · exact hdisj (hPdisj 3 _ (mem_of_mem_erase (hA.2.2.2.1 hci)) _ (mem_of_mem_erase (hB.2.2.2.1 (hc.symm.trans hci))) hAB')
      · exact hAB' ((hA.2.2.2.2.1 hci).trans (hB.2.2.2.2.1 (hc.symm.trans hci)).symm)
      · exact hAB' ((hA.2.2.2.2.2.1 hci).trans (hB.2.2.2.2.2.1 (hc.symm.trans hci)).symm)
      · exact hAB' ((hA.2.2.2.2.2.2 hci).trans (hB.2.2.2.2.2.2 (hc.symm.trans hci)).symm)
    let N : Fin 7 → Space := fun i =>
      match i with
      | ⟨0, _⟩ => {{v₀, u₂}}
      | ⟨1, _⟩ => {{v₀, u₁}}
      | ⟨2, _⟩ => {{u₁, p1}, {u₂, p2}, {v₀, p3}}
      | ⟨3, _⟩ => {{u₁, q1}, {u₂, q2}, {v₀, q3}}
      | ⟨4, _⟩ => {{v₀, t3}}
      | ⟨5, _⟩ => {{u₁, r1}, {u₂, r2}, {v₀, r3}}
      | ⟨6, _⟩ => {{u₁, s1}, {u₂, s2}, {v₀, s3}}
    have hN_sub : ∀ i, N i ⊆ PSet L := by
      intro i e he; fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
      · rw [he]; exact cone_pair_mem hsize hlin hcov hd0 hv02
      · rw [he]; exact cone_pair_mem hsize hlin hcov hd0 hv01
      · rcases he with rfl | rfl | rfl
        · exact hp_u1Q p1 hp1Q (hnot_t1 p1 hp1Q fun h => hwL1 (h ▸ hp1L1))
        · exact hp_u2Q p2 hp2Q (ht2_eq1.symm ▸ hnot_t1 p2 hp2Q fun h => hwL1 (h ▸ hp2L1))
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 p3 hp3Q)
      · rcases he with rfl | rfl | rfl
        · exact hp_u1Q q1 hq1Q (hnot_t1 q1 hq1Q fun h => hwM1 (h ▸ hq1M1))
        · exact hp_u2Q q2 hq2Q (ht2_eq1.symm ▸ hnot_t1 q2 hq2Q fun h => hwM1 (h ▸ hq2M1))
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 q3 hq3Q)
      · rw [he]; exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 t3 ht3Q)
      · rcases he with rfl | rfl | rfl
        · exact hp_u1Q r1 hr1Q (hnot_t1 r1 hr1Q hr1_av.1)
        · exact hp_u2Q r2 hr2Q (ht2_eq1.symm ▸ hnot_t1 r2 hr2Q hr2_av.1)
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 r3 hr3Q)
      · rcases he with rfl | rfl | rfl
        · exact hp_u1Q s1 hs1Q (hnot_t1 s1 hs1Q hs1_av.1)
        · exact hp_u2Q s2 hs2Q (ht2_eq1.symm ▸ hnot_t1 s2 hs2Q hs2_av.1)
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 s3 hs3Q)
    have hN_match : ∀ i, ∀ e1 ∈ N i, ∀ e2 ∈ N i, e1 ≠ e2 → Disjoint e1 e2 := by
      intro i e1 he1 e2 he2 hne; fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he1 he2
      · exact absurd (he1.trans he2.symm) hne
      · exact absurd (he1.trans he2.symm) hne
      · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne h12 (hQ_ne_u1 p2 hp2Q).symm (hQ_ne_u2 p1 hp1Q) hp12
        · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 p3 hp3Q).symm (hQ_ne_v0 p1 hp1Q) hp13
        · exact (disjoint_pair_of_ne h12 (hQ_ne_u1 p2 hp2Q).symm (hQ_ne_u2 p1 hp1Q) hp12).symm
        · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 p3 hp3Q).symm (hQ_ne_v0 p2 hp2Q) hp23
        · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 p3 hp3Q).symm (hQ_ne_v0 p1 hp1Q) hp13).symm
        · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 p3 hp3Q).symm (hQ_ne_v0 p2 hp2Q) hp23).symm
      · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne h12 (hQ_ne_u1 q2 hq2Q).symm (hQ_ne_u2 q1 hq1Q) hq12
        · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 q3 hq3Q).symm (hQ_ne_v0 q1 hq1Q) hq13
        · exact (disjoint_pair_of_ne h12 (hQ_ne_u1 q2 hq2Q).symm (hQ_ne_u2 q1 hq1Q) hq12).symm
        · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 q3 hq3Q).symm (hQ_ne_v0 q2 hq2Q) hq23
        · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 q3 hq3Q).symm (hQ_ne_v0 q1 hq1Q) hq13).symm
        · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 q3 hq3Q).symm (hQ_ne_v0 q2 hq2Q) hq23).symm
      · exact absurd (he1.trans he2.symm) hne
      · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne h12 (hQ_ne_u1 r2 hr2Q).symm (hQ_ne_u2 r1 hr1Q) (Ne.symm hr2_av.2.2)
        · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 r3 hr3Q).symm (hQ_ne_v0 r1 hr1Q) (Ne.symm hr3_av.2.1)
        · exact (disjoint_pair_of_ne h12 (hQ_ne_u1 r2 hr2Q).symm (hQ_ne_u2 r1 hr1Q) (Ne.symm hr2_av.2.2)).symm
        · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 r3 hr3Q).symm (hQ_ne_v0 r2 hr2Q) (Ne.symm hr3_av.2.2)
        · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 r3 hr3Q).symm (hQ_ne_v0 r1 hr1Q) (Ne.symm hr3_av.2.1)).symm
        · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 r3 hr3Q).symm (hQ_ne_v0 r2 hr2Q) (Ne.symm hr3_av.2.2)).symm
      · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne h12 (hQ_ne_u1 s2 hs2Q).symm (hQ_ne_u2 s1 hs1Q) (Ne.symm hs2_av.2.2.2)
        · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 s3 hs3Q).symm (hQ_ne_v0 s1 hs1Q) (Ne.symm hs3_av.2.2.1)
        · exact (disjoint_pair_of_ne h12 (hQ_ne_u1 s2 hs2Q).symm (hQ_ne_u2 s1 hs1Q) (Ne.symm hs2_av.2.2.2)).symm
        · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 s3 hs3Q).symm (hQ_ne_v0 s2 hs2Q) (Ne.symm hs3_av.2.2.2)
        · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 s3 hs3Q).symm (hQ_ne_v0 s1 hs1Q) (Ne.symm hs3_av.2.2.1)).symm
        · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 s3 hs3Q).symm (hQ_ne_v0 s2 hs2Q) (Ne.symm hs3_av.2.2.2)).symm
    have hN_avoid : ∀ A : ↑(TSet L), ∀ e ∈ N (c A), Disjoint A.1 e := by
      intro A e he
      have hv0A : v₀ ∉ A.1 := fun h => by
        have := hv₀ A.1 (mem_filter.mp A.2).1 h; have := triple_card_eq3 hmax A.2; omega
      have hA := hc_mem A
      generalize hci : c A = ci
      fin_cases ci <;> rw [hci] at he <;> simp only [N, mem_insert, mem_singleton] at he
      · rw [he, disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hv0A
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hP0er_TQ (hA.1 hci)) h)).2 (by simp [U])
      · rw [he, disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hv0A
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPi_TQ 1 (by decide) (hA.2.1 hci)) h)).2 (by simp [U])
      · have hA2 := hA.2.2.1 hci
        have hdisjA := hPdisj 2 A.1 (mem_of_mem_erase hA2) L₁ hL1P2 (mem_erase.mp hA2).1
        rcases he with rfl | rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPi_TQ 2 (by decide) (mem_of_mem_erase hA2)) h)).2 (by simp [U])
        · exact fun h => disjoint_left.mp hdisjA h hp1L1
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPi_TQ 2 (by decide) (mem_of_mem_erase hA2)) h)).2 (by simp [U])
        · exact fun h => disjoint_left.mp hdisjA h hp2L1
        · exact hv0A
        · exact fun h => disjoint_left.mp hdisjA h hp3L1
      · have hA3 := hA.2.2.2.1 hci
        have hdisjA := hPdisj 3 A.1 (mem_of_mem_erase hA3) M₁ hM1P3 (mem_erase.mp hA3).1
        rcases he with rfl | rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPi_TQ 3 (by decide) (mem_of_mem_erase hA3)) h)).2 (by simp [U])
        · exact fun h => disjoint_left.mp hdisjA h hq1M1
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPi_TQ 3 (by decide) (mem_of_mem_erase hA3)) h)).2 (by simp [U])
        · exact fun h => disjoint_left.mp hdisjA h hq2M1
        · exact hv0A
        · exact fun h => disjoint_left.mp hdisjA h hq3M1
      · rw [he, hA.2.2.2.2.1 hci, disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx <;> rw [hx]
        · exact hA.2.2.2.2.1 hci ▸ hv0A
        · exact hnot_t1 t3 ht3Q (mem_erase.mp ht3_m).1
      · rw [hA.2.2.2.2.2.1 hci]
        rcases he with rfl | rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with hx | hx <;> rw [hx]
        · exact fun h => hQ_ne_u1 u₁ (hL1_subQ h) rfl
        · exact (mem_sdiff.mp hr1_m).2
        · exact fun h => hQ_ne_u2 u₂ (hL1_subQ h) rfl
        · exact (mem_sdiff.mp hr2_m).2
        · exact fun h => hQ_ne_v0 v₀ (hL1_subQ h) rfl
        · exact (mem_sdiff.mp hr3_m).2
      · rw [hA.2.2.2.2.2.2 hci]
        rcases he with rfl | rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with hx | hx <;> rw [hx]
        · exact fun h => hQ_ne_u1 u₁ (hM1_subQ h) rfl
        · exact (mem_sdiff.mp hs1_m).2
        · exact fun h => hQ_ne_u2 u₂ (hM1_subQ h) rfl
        · exact (mem_sdiff.mp hs2_m).2
        · exact fun h => hQ_ne_v0 v₀ (hM1_subQ h) rfl
        · exact (mem_sdiff.mp hs3_m).2
    have hN_unique : ∀ i j : Fin 7, i ≠ j → Disjoint (N i) (N j) := by
      let owner (e : Block) : Fin 7 :=
        if v₀ ∈ e then
          if u₂ ∈ e then 0 else if u₁ ∈ e then 1 else if p3 ∈ e then 2 else
          if q3 ∈ e then 3 else if t3 ∈ e then 4 else if r3 ∈ e then 5 else 6
        else if u₁ ∈ e then
          if p1 ∈ e then 2 else if q1 ∈ e then 3 else if r1 ∈ e then 5 else 6
        else
          if p2 ∈ e then 2 else if q2 ∈ e then 3 else if r2 ∈ e then 5 else 6
      have hmp (x y z : Point) : z ∈ ({x, y} : Block) ↔ z = x ∨ z = y := by simp
      have hown : ∀ i : Fin 7, ∀ e ∈ N i, owner e = i := by
        intro i e he; fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
        · rw [he]; simp only [owner, hmp, true_or, or_true, ↓reduceIte]; rfl
        · rw [he]; simp only [owner, hmp, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hv02 h; exact h12.symm h)]; rfl
        · rcases he with rfl | rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 p1 hp1Q h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 p2 hp2Q h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 p2 hp2Q h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 p3 hp3Q h.symm),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 p3 hp3Q h.symm)]; rfl
        · rcases he with rfl | rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 q1 hq1Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u1 p1 hp1Q h; exact hqp1 h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 q2 hq2Q h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 q2 hq2Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u2 p2 hp2Q h; exact hqp2 h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 q3 hq3Q h.symm),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 q3 hq3Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 p3 hp3Q h; exact hqp3 h.symm)]; rfl
        · rw [he]; simp only [owner, hmp, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 t3 ht3Q h.symm),
            if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 t3 ht3Q h.symm),
            if_neg (by rintro (h | h); exact hQ_ne_v0 p3 hp3Q h; exact ht3_av.1 h.symm),
            if_neg (by rintro (h | h); exact hQ_ne_v0 q3 hq3Q h; exact ht3_av.2.1 h.symm)]; rfl
        · rcases he with rfl | rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 r1 hr1Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u1 p1 hp1Q h; exact hne_L1 r1 hr1_m p1 hp1L1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u1 q1 hq1Q h; exact hr1_av.2 h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 r2 hr2Q h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 r2 hr2Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u2 p2 hp2Q h; exact hne_L1 r2 hr2_m p2 hp2L1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u2 q2 hq2Q h; exact hr2_av.2.1 h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 r3 hr3Q h.symm),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 r3 hr3Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 p3 hp3Q h; exact hne_L1 r3 hr3_m p3 hp3L1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 q3 hq3Q h; exact hr3_av.1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 t3 ht3Q h; exact ht3_av.2.2.1 h)]; rfl
        · rcases he with rfl | rfl | rfl
          · simp only [owner, hmp, true_or, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 s1 hs1Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u1 p1 hp1Q h; exact hs1_av.2.1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u1 q1 hq1Q h; exact hne_M1 s1 hs1_m q1 hq1M1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u1 r1 hr1Q h; exact hs1_av.2.2 h.symm)]; rfl
          · simp only [owner, hmp, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 s2 hs2Q h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 s2 hs2Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u2 p2 hp2Q h; exact hs2_av.2.1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u2 q2 hq2Q h; exact hne_M1 s2 hs2_m q2 hq2M1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u2 r2 hr2Q h; exact hs2_av.2.2.1 h.symm)]; rfl
          · simp only [owner, hmp, true_or, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 s3 hs3Q h.symm),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 s3 hs3Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 p3 hp3Q h; exact hs3_av.1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 q3 hq3Q h; exact hne_M1 s3 hs3_m q3 hq3M1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 t3 ht3Q h; exact ht3_av.2.2.2 h),
              if_neg (by rintro (h | h); exact hQ_ne_v0 r3 hr3Q h; exact hs3_av.2.1 h.symm)]; rfl
      intro i j hij; rw [disjoint_left]; intro e hei hej
      exact hij ((hown i e hei).symm.trans (hown j e hej))
    -- Degrees: ≤ 4 on {v₀, u₁, u₂, p3} ∪ (Q \ B), ≤ 5 on B \ {p3} (card 2!)
    have hdeg_le4 : ∀ v, v ∉ B.erase p3 → deg (PSet L \ Absorbed N) v ≤ 4 := by
      intro v hv
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
      by_cases hv0 : v = v₀
      · subst v
        let S7 : Space := {({v₀, u₂} : Block), ({v₀, u₁} : Block), ({v₀, p3} : Block), ({v₀, q3} : Block), ({v₀, t3} : Block), ({v₀, r3} : Block), ({v₀, s3} : Block)}
        have h7 : S7.card = 7 := by
          have pne := fun {x y : Point} (hx : x ≠ v₀) (hy : y ≠ v₀) (hxy : x ≠ y) => pair_ne_of_left_eq hx hy hxy
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv02 hv01 h12.symm, pne hv02 (hQ_ne_v0 p3 hp3Q) (hQ_ne_u2 p3 hp3Q).symm, pne hv02 (hQ_ne_v0 q3 hq3Q) (hQ_ne_u2 q3 hq3Q).symm, pne hv02 (hQ_ne_v0 t3 ht3Q) (hQ_ne_u2 t3 ht3Q).symm, pne hv02 (hQ_ne_v0 r3 hr3Q) (hQ_ne_u2 r3 hr3Q).symm, pne hv02 (hQ_ne_v0 s3 hs3Q) (hQ_ne_u2 s3 hs3Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv01 (hQ_ne_v0 p3 hp3Q) (hQ_ne_u1 p3 hp3Q).symm, pne hv01 (hQ_ne_v0 q3 hq3Q) (hQ_ne_u1 q3 hq3Q).symm, pne hv01 (hQ_ne_v0 t3 ht3Q) (hQ_ne_u1 t3 ht3Q).symm, pne hv01 (hQ_ne_v0 r3 hr3Q) (hQ_ne_u1 r3 hr3Q).symm, pne hv01 (hQ_ne_v0 s3 hs3Q) (hQ_ne_u1 s3 hs3Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_v0 p3 hp3Q) (hQ_ne_v0 q3 hq3Q) hqp3.symm, pne (hQ_ne_v0 p3 hp3Q) (hQ_ne_v0 t3 ht3Q) (Ne.symm ht3_av.1), pne (hQ_ne_v0 p3 hp3Q) (hQ_ne_v0 r3 hr3Q) (hne_L1 r3 hr3_m p3 hp3L1).symm, pne (hQ_ne_v0 p3 hp3Q) (hQ_ne_v0 s3 hs3Q) (Ne.symm hs3_av.1)⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_v0 q3 hq3Q) (hQ_ne_v0 t3 ht3Q) (Ne.symm ht3_av.2.1), pne (hQ_ne_v0 q3 hq3Q) (hQ_ne_v0 r3 hr3Q) (Ne.symm hr3_av.1), pne (hQ_ne_v0 q3 hq3Q) (hQ_ne_v0 s3 hs3Q) (hne_M1 s3 hs3_m q3 hq3M1).symm⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_v0 t3 ht3Q) (hQ_ne_v0 r3 hr3Q) ht3_av.2.2.1, pne (hQ_ne_v0 t3 ht3Q) (hQ_ne_v0 s3 hs3Q) ht3_av.2.2.2⟩),
            card_insert_of_notMem (by simp only [mem_singleton]; exact pne (hQ_ne_v0 r3 hr3Q) (hQ_ne_v0 s3 hs3Q) (Ne.symm hs3_av.2.1)),
            card_singleton]
        have hle := deg_sdiff_ge_of_edges hN_sub v₀ (E' := S7)
          (by intro e he; simp only [S7, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨4, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
          (by intro e he; simp only [S7, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        rw [h7] at hle; omega
      · by_cases hv1 : v = u₁
        · subst v
          let S5 : Space := {({v₀, u₁} : Block), ({u₁, p1} : Block), ({u₁, q1} : Block), ({u₁, r1} : Block), ({u₁, s1} : Block)}
          have h5 : S5.card = 5 := by
            have pne := fun {x y : Point} (hx : x ≠ u₁) (hy : y ≠ u₁) (hxy : x ≠ y) => pair_ne_of_left_eq hx hy hxy
            rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pair_ne_of_disj_pt hv01.symm (hQ_ne_v0 p1 hp1Q).symm, pair_ne_of_disj_pt hv01.symm (hQ_ne_v0 q1 hq1Q).symm, pair_ne_of_disj_pt hv01.symm (hQ_ne_v0 r1 hr1Q).symm, pair_ne_of_disj_pt hv01.symm (hQ_ne_v0 s1 hs1Q).symm⟩),
              card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_u1 p1 hp1Q) (hQ_ne_u1 q1 hq1Q) hqp1.symm, pne (hQ_ne_u1 p1 hp1Q) (hQ_ne_u1 r1 hr1Q) (hne_L1 r1 hr1_m p1 hp1L1).symm, pne (hQ_ne_u1 p1 hp1Q) (hQ_ne_u1 s1 hs1Q) (Ne.symm hs1_av.2.1)⟩),
              card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_u1 q1 hq1Q) (hQ_ne_u1 r1 hr1Q) (Ne.symm hr1_av.2), pne (hQ_ne_u1 q1 hq1Q) (hQ_ne_u1 s1 hs1Q) (hne_M1 s1 hs1_m q1 hq1M1).symm⟩),
              card_insert_of_notMem (by simp only [mem_singleton]; exact pne (hQ_ne_u1 r1 hr1Q) (hQ_ne_u1 s1 hs1Q) (Ne.symm hs1_av.2.2)),
              card_singleton]
          have hle := deg_sdiff_ge_of_edges hN_sub u₁ (E' := S5)
            (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl
                · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
            (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl <;> simp)
          rw [h5] at hle; omega
        · by_cases hv2 : v = u₂
          · subst v
            let S5 : Space := {({v₀, u₂} : Block), ({u₂, p2} : Block), ({u₂, q2} : Block), ({u₂, r2} : Block), ({u₂, s2} : Block)}
            have h5 : S5.card = 5 := by
              have pne := fun {x y : Point} (hx : x ≠ u₂) (hy : y ≠ u₂) (hxy : x ≠ y) => pair_ne_of_left_eq hx hy hxy
              rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pair_ne_of_disj_pt hv02.symm (hQ_ne_v0 p2 hp2Q).symm, pair_ne_of_disj_pt hv02.symm (hQ_ne_v0 q2 hq2Q).symm, pair_ne_of_disj_pt hv02.symm (hQ_ne_v0 r2 hr2Q).symm, pair_ne_of_disj_pt hv02.symm (hQ_ne_v0 s2 hs2Q).symm⟩),
                card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_u2 p2 hp2Q) (hQ_ne_u2 q2 hq2Q) hqp2.symm, pne (hQ_ne_u2 p2 hp2Q) (hQ_ne_u2 r2 hr2Q) (hne_L1 r2 hr2_m p2 hp2L1).symm, pne (hQ_ne_u2 p2 hp2Q) (hQ_ne_u2 s2 hs2Q) (Ne.symm hs2_av.2.1)⟩),
                card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_u2 q2 hq2Q) (hQ_ne_u2 r2 hr2Q) (Ne.symm hr2_av.2.1), pne (hQ_ne_u2 q2 hq2Q) (hQ_ne_u2 s2 hs2Q) (hne_M1 s2 hs2_m q2 hq2M1).symm⟩),
                card_insert_of_notMem (by simp only [mem_singleton]; exact pne (hQ_ne_u2 r2 hr2Q) (hQ_ne_u2 s2 hs2Q) (Ne.symm hs2_av.2.2.1)),
                card_singleton]
            have hle := deg_sdiff_ge_of_edges hN_sub u₂ (E' := S5)
              (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl
                  · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
                  · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
                  · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
                  · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
                  · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
              (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp)
            rw [h5] at hle; omega
          · have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ v⟩, by simp [U, hv1, hv2]⟩
            by_cases hvp3 : v = p3
            · subst v
              have h3 : 3 ≤ deg (TSet L) p3 := (hB_deg3 p3 hp3B).symm.le.trans (card_le_card (filter_subset_filter _ hTQ_sub))
              have hle := deg_sdiff_ge_of_edges hN_sub p3 (E' := {({v₀, p3} : Block)})
                (by intro e he; rw [mem_singleton.mp he]; exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩)
                (by intro e he; rw [mem_singleton.mp he]; simp)
              rw [card_singleton] at hle; omega
            · have hvnotB : v ∉ B := fun h => hv (mem_erase.mpr ⟨hvp3, h⟩)
              have h4 := hQ_notB_deg4 v hvQ hvnotB
              have hle : deg (PSet L \ Absorbed N) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
              omega
    have hdeg_le5 : ∀ v, deg (PSet L \ Absorbed N) v ≤ 5 := by
      intro v
      by_cases hv : v ∈ B.erase p3
      · have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
        have h3 : 3 ≤ deg (TSet L) v := (hB_deg3 v (mem_of_mem_erase hv)).symm.le.trans (card_le_card (filter_subset_filter _ hTQ_sub))
        have hle : deg (PSet L \ Absorbed N) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
        omega
      · exact (hdeg_le4 v hv).trans (by decide)
    exact color_of_simple_seed hsize (by decide) hc_prop
      (Compatible.mk hN_sub hN_match hN_avoid hN_unique) hdeg_le5
      (fun S hS hne => forest_of_card_le_two (by
        have hsub : S ⊆ B.erase p3 := fun x hx => by
          by_contra hnot
          have hx5 : deg (PSet L \ Absorbed N) x = 5 := (mem_filter.mp (hS hx)).2
          have := hdeg_le4 x hnot; omega
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hp3B, hB3])) hne
        (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2))
  · -- m = 13: TSet L = insert t₁ (insert t₂ TQ), t₁ ∩ Q ⊆ B, t₂ ∩ Q ⊆ B, {u₁, u₂} ∈ PSet L
    have hm13_eq : (TSet L).card = 13 := by omega
    have ht12 : t₁ ≠ t₂ := by
      intro heq
      have hsub : (TSet L).filter (fun t => ¬ t ⊆ Q) ⊆ {t₁} := by
        intro a ha; obtain ⟨haT, hnotQ⟩ := mem_filter.mp ha
        obtain ⟨x, hxa, hxnotQ⟩ := not_subset.mp hnotQ
        have hxv0 : x ≠ v₀ := fun h => by
          subst h; have := hv₀ a (mem_filter.mp haT).1 hxa; have := triple_card_eq3 hmax haT; omega
        have hxU : x ∈ U := by
          by_contra h; exact hxnotQ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv0, mem_univ x⟩, h⟩)
        simp only [U, mem_insert, mem_singleton] at hxU
        rcases hxU with rfl | rfl
        · exact mem_singleton.mpr (mem_singleton.mp (ht1_eq ▸ mem_filter.mpr ⟨haT, hxa⟩))
        · exact mem_singleton.mpr ((mem_singleton.mp (ht2_eq ▸ mem_filter.mpr ⟨haT, hxa⟩)).trans heq.symm)
      have hcard := card_le_card hsub
      have hsp := card_filter_add_card_filter_not (s := TSet L) (p := fun t => t ⊆ Q)
      change TQ.card + ((TSet L).filter fun t => ¬ t ⊆ Q).card = (TSet L).card at hsp
      rw [hTQ, hm13_eq] at hsp; simp at hcard; omega
    have hT_eq : TSet L = insert t₁ (insert t₂ TQ) := by
      symm; exact eq_of_subset_of_card_le (insert_subset ht1T (insert_subset ht2T hTQ_sub))
        (by rw [card_insert_of_notMem (by simp [ht12, ht1_notQ]), card_insert_of_notMem ht2_notQ, hTQ, hm13_eq])
    have hu2_nt1 : u₂ ∉ t₁ := fun h => ht12 ((mem_singleton.mp (ht2_eq ▸ mem_filter.mpr ⟨ht1T, h⟩)))
    have hu1_nt2 : u₁ ∉ t₂ := fun h => ht12.symm ((mem_singleton.mp (ht1_eq ▸ mem_filter.mpr ⟨ht2T, h⟩)))
    have hp_u12 : ({u₁, u₂} : Block) ∈ PSet L :=
      pair_mem_of_not_in_triple hsize hlin hcov h12 fun a ha hsub =>
        hu2_nt1 ((mem_singleton.mp (ht1_eq ▸ mem_filter.mpr ⟨ha, hsub (by simp)⟩)) ▸ hsub (by simp))
    -- t₁ ∩ Q ⊆ B and t₂ ∩ Q ⊆ B (since any pair outside B in Q is already covered by TQ)
    have hsub_B : ∀ t ∈ TSet L, (t ∩ Q).card = 2 → t ∉ TQ → t ∩ Q ⊆ B := by
      intro t htT hc2 htnotQ x hx
      obtain ⟨hxt, hxQ⟩ := mem_inter.mp hx
      obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hx, hc2]; omega : 0 < ((t ∩ Q).erase x).card)
      obtain ⟨hyx, hyi⟩ := mem_erase.mp hy
      obtain ⟨hyt, hyQ⟩ := mem_inter.mp hyi
      by_contra hxnotB
      have hx4 : deg TQ x = 4 := by
        have hge4 : ¬ deg TQ x < 4 := fun h => hxnotB (mem_filter.mpr ⟨hxQ, h⟩)
        have := hdeg_le4 x hxQ; omega
      obtain ⟨a, haTQ, hxa, hya⟩ := hcov_deg4 x hxQ hx4 y hyQ hyx
      have hne : t ≠ a := fun h => htnotQ (h ▸ haTQ)
      have h2 : 2 ≤ (t ∩ a).card := (card_pair hyx.symm) ▸ card_le_card (by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩)
      have := hlin t (mem_filter.mp htT).1 a (mem_filter.mp (hTQ_sub haTQ)).1 hne; omega
    have ht1_cap : (t₁ ∩ Q).card = 2 := by
      have heq : t₁ ∩ Q = t₁.erase u₁ := by
        ext x; simp only [mem_inter, mem_erase]
        refine ⟨fun ⟨h1, h2⟩ => ⟨hQ_ne_u1 x h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => by
          subst h; have := hv₀ t₁ (mem_filter.mp ht1T).1 h2; have := triple_card_eq3 hmax ht1T; omega, mem_univ x⟩, by
          simp only [U, mem_insert, mem_singleton, not_or]; exact ⟨h1, fun h => hu2_nt1 (h ▸ h2)⟩⟩⟩⟩
      rw [heq, card_erase_of_mem hu1t1, triple_card_eq3 hmax ht1T]
    have ht2_cap : (t₂ ∩ Q).card = 2 := by
      have heq : t₂ ∩ Q = t₂.erase u₂ := by
        ext x; simp only [mem_inter, mem_erase]
        refine ⟨fun ⟨h1, h2⟩ => ⟨hQ_ne_u2 x h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => by
          subst h; have := hv₀ t₂ (mem_filter.mp ht2T).1 h2; have := triple_card_eq3 hmax ht2T; omega, mem_univ x⟩, by
          simp only [U, mem_insert, mem_singleton, not_or]; exact ⟨fun h => hu1_nt2 (h ▸ h2), h1⟩⟩⟩⟩
      rw [heq, card_erase_of_mem hu2t2, triple_card_eq3 hmax ht2T]
    have ht1_subB : t₁ ∩ Q ⊆ B := hsub_B t₁ ht1T ht1_cap ht1_notQ
    have ht2_subB : t₂ ∩ Q ⊆ B := hsub_B t₂ ht2T ht2_cap ht2_notQ
    have hQB_not1 : ∀ x ∈ Q \ B, x ∉ t₁ := fun x hx hxt1 => (mem_sdiff.mp hx).2 (ht1_subB (mem_inter.mpr ⟨hxt1, (mem_sdiff.mp hx).1⟩))
    have hQB_not2 : ∀ x ∈ Q \ B, x ∉ t₂ := fun x hx hxt2 => (mem_sdiff.mp hx).2 (ht2_subB (mem_inter.mpr ⟨hxt2, (mem_sdiff.mp hx).1⟩))
    -- Pick M₁ ∈ P 3, m3 ∈ M₁ ∩ B, {m1, m2} = M₁.erase m3 ⊆ Q \ B
    obtain ⟨M₁, hM1P3⟩ := card_pos.mp (by rw [hPcard 3]; decide : 0 < (P 3).card)
    have hM1_card : M₁.card = 3 := hH3 M₁ (hPsub 3 hM1P3)
    have hM1_subQ : M₁ ⊆ Q := hTQ_inQ M₁ (hPi_TQ 3 (by decide) hM1P3)
    obtain ⟨m3, hm3_eq⟩ := card_eq_one.mp (hPi_inter_B 3 (by decide) M₁ hM1P3)
    have hm3_mem : m3 ∈ M₁ ∩ B := by rw [hm3_eq]; exact mem_singleton_self m3
    have hm3M1 : m3 ∈ M₁ := (mem_inter.mp hm3_mem).1
    have hm3B : m3 ∈ B := (mem_inter.mp hm3_mem).2
    obtain ⟨m1, m2, hm12, hm12_eq⟩ := card_eq_two.mp (by rw [card_erase_of_mem hm3M1, hM1_card] : (M₁.erase m3).card = 2)
    have hm1_er : m1 ∈ M₁.erase m3 := by rw [hm12_eq]; simp
    have hm2_er : m2 ∈ M₁.erase m3 := by rw [hm12_eq]; simp
    have hm13 : m1 ≠ m3 := (mem_erase.mp hm1_er).1
    have hm23 : m2 ≠ m3 := (mem_erase.mp hm2_er).1
    have hm1M1 : m1 ∈ M₁ := (mem_erase.mp hm1_er).2
    have hm2M1 : m2 ∈ M₁ := (mem_erase.mp hm2_er).2
    have hm1_notB : m1 ∉ B := fun h => hm13 (mem_singleton.mp (hm3_eq ▸ mem_inter.mpr ⟨hm1M1, h⟩))
    have hm2_notB : m2 ∉ B := fun h => hm23 (mem_singleton.mp (hm3_eq ▸ mem_inter.mpr ⟨hm2M1, h⟩))
    have hm1QB : m1 ∈ Q \ B := mem_sdiff.mpr ⟨hM1_subQ hm1M1, hm1_notB⟩
    have hm2QB : m2 ∈ Q \ B := mem_sdiff.mpr ⟨hM1_subQ hm2M1, hm2_notB⟩
    -- Pick b₀ ∈ B.erase m3, p2, p3, q1, q3, r1, r2 ∈ Q \ B, r3 ∈ Q \ M₁
    obtain ⟨b₀, hb0_er⟩ := card_pos.mp (by rw [card_erase_of_mem hm3B, hB3]; decide : 0 < (B.erase m3).card)
    have hb0m3 : b₀ ≠ m3 := (mem_erase.mp hb0_er).1
    have hb0B : b₀ ∈ B := (mem_erase.mp hb0_er).2
    have hQB6 : (Q \ B).card = 6 := by rw [card_sdiff_of_subset hB_sub, hQ9, hB3]
    have hQM1_6 : (Q \ M₁).card = 6 := by rw [card_sdiff_of_subset hM1_subQ, hQ9, hM1_card]
    obtain ⟨p2, hp2QB, hp2_av⟩ := exists_distinct_avoid (s := Q \ B) (forb := {m2}) (by rw [hQB6]; simp)
    obtain ⟨p3, hp3QB, hp3_av⟩ := exists_distinct_avoid (s := Q \ B) (forb := {p2}) (by rw [hQB6]; simp)
    obtain ⟨q1, hq1QB, hq1_av⟩ := exists_distinct_avoid (s := Q \ B) (forb := {m1}) (by rw [hQB6]; simp)
    obtain ⟨q3, hq3QB, hq3_av⟩ := exists_distinct_avoid (s := Q \ B) (forb := {q1, p3})
      (by rw [hQB6]; exact (card_insert_le _ _).trans_lt (by simp))
    obtain ⟨r1, hr1QB, hr1_av⟩ := exists_distinct_avoid (s := Q \ B) (forb := {m1, m2, q1})
      (by rw [hQB6]; exact (card_insert_le _ _).trans_lt ((Nat.add_le_add_right (card_insert_le _ _) 1).trans_lt (by simp)))
    obtain ⟨r2, hr2QB, hr2_av⟩ := exists_distinct_avoid (s := Q \ B) (forb := {m1, m2, p2, r1})
      (by rw [hQB6]; exact (card_insert_le _ _).trans_lt ((Nat.add_le_add_right (card_insert_le _ _) 1).trans_lt
        ((Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1).trans_lt (by simp))))
    obtain ⟨r3, hr3_m, hr3_av⟩ := exists_distinct_avoid (s := Q \ M₁) (forb := {b₀, p3, q3, r1, r2})
      (by rw [hQM1_6]; exact (card_insert_le _ _).trans_lt ((Nat.add_le_add_right (card_insert_le _ _) 1).trans_lt
        ((Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1).trans_lt
          ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1) 1).trans_lt (by simp)))))
    simp only [mem_insert, mem_singleton, not_or] at hp2_av hp3_av hq1_av hq3_av hr1_av hr2_av hr3_av
    have hm1Q := hM1_subQ hm1M1; have hm2Q := hM1_subQ hm2M1; have hm3Q := hM1_subQ hm3M1
    have hb0Q := hB_sub hb0B; have hp2Q := (mem_sdiff.mp hp2QB).1; have hp3Q := (mem_sdiff.mp hp3QB).1
    have hq1Q := (mem_sdiff.mp hq1QB).1; have hq3Q := (mem_sdiff.mp hq3QB).1
    have hr1Q := (mem_sdiff.mp hr1QB).1; have hr2Q := (mem_sdiff.mp hr2QB).1; have hr3Q := (mem_sdiff.mp hr3_m).1
    have hr1_nM1 : r1 ∉ M₁ := fun h => by
      have hm : r1 ∈ M₁.erase m3 := mem_erase.mpr ⟨fun he => (mem_sdiff.mp hr1QB).2 (he ▸ hm3B), h⟩
      rw [hm12_eq] at hm; simp only [mem_insert, mem_singleton] at hm
      exact hm.elim hr1_av.1 hr1_av.2.1
    have hr2_nM1 : r2 ∉ M₁ := fun h => by
      have hm : r2 ∈ M₁.erase m3 := mem_erase.mpr ⟨fun he => (mem_sdiff.mp hr2QB).2 (he ▸ hm3B), h⟩
      rw [hm12_eq] at hm; simp only [mem_insert, mem_singleton] at hm
      exact hm.elim hr2_av.1 hr2_av.2.1
    have hQB_ne_B : ∀ x ∈ Q \ B, ∀ y ∈ B, x ≠ y := fun x hx y hy h => (mem_sdiff.mp hx).2 (h ▸ hy)
    have hne_M1 : ∀ x ∈ Q \ M₁, ∀ y ∈ M₁, x ≠ y := fun x hx y hy h => (mem_sdiff.mp hx).2 (h ▸ hy)
    let c : ↑(TSet L) → Fin 7 := fun A =>
      if A.1 ∈ (P 0).erase B then 0 else if A.1 ∈ P 1 then 1
      else if A.1 ∈ P 2 then 2 else if A.1 ∈ (P 3).erase M₁ then 3
      else if A.1 = t₁ then 4 else if A.1 = t₂ then 5 else 6
    have hc_mem : ∀ A : ↑(TSet L),
        (c A = 0 → A.1 ∈ (P 0).erase B) ∧ (c A = 1 → A.1 ∈ P 1) ∧
        (c A = 2 → A.1 ∈ P 2) ∧ (c A = 3 → A.1 ∈ (P 3).erase M₁) ∧
        (c A = 4 → A.1 = t₁) ∧ (c A = 5 → A.1 = t₂) ∧ (c A = 6 → A.1 = M₁) := by
      intro A; simp only [c]
      by_cases h0 : A.1 ∈ (P 0).erase B
      · rw [if_pos h0]; exact ⟨fun _ => h0, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h0]
      by_cases h1 : A.1 ∈ P 1
      · rw [if_pos h1]; exact ⟨fun h => absurd h (by decide), fun _ => h1, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h1]
      by_cases h2 : A.1 ∈ P 2
      · rw [if_pos h2]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h2]
      by_cases h3 : A.1 ∈ (P 3).erase M₁
      · rw [if_pos h3]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h3, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h3]
      by_cases h4 : A.1 = t₁
      · rw [if_pos h4]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h4, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rw [if_neg h4]
      by_cases h5 : A.1 = t₂
      · rw [if_pos h5]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h5, fun h => absurd h (by decide)⟩
      rw [if_neg h5]
      refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
      have hm : A.1 ∈ insert t₁ (insert t₂ TQ) := hT_eq ▸ A.2
      have hAQ : A.1 ∈ TQ := (mem_insert.mp ((mem_insert.mp hm).resolve_left h4)).resolve_left h5
      rcases hTQ_split A.1 hAQ with p0 | p1 | p2 | p3
      · exact absurd p0 h0
      · exact absurd p1 h1
      · exact absurd p2 h2
      · by_contra hneM; exact h3 (mem_erase.mpr ⟨hneM, p3⟩)
    have hc_prop : ∀ A B : ↑(TSet L), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
      intro A B hAB ⟨x, hx⟩ hc
      have hAB' : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
      have hdisj : Disjoint A.1 B.1 → False := fun hd => disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
      have hA := hc_mem A; have hB := hc_mem B
      generalize hci : c A = ci; fin_cases ci
      · exact hdisj (hPdisj 0 _ (mem_of_mem_erase (hA.1 hci)) _ (mem_of_mem_erase (hB.1 (hc.symm.trans hci))) hAB')
      · exact hdisj (hPdisj 1 _ (hA.2.1 hci) _ (hB.2.1 (hc.symm.trans hci)) hAB')
      · exact hdisj (hPdisj 2 _ (hA.2.2.1 hci) _ (hB.2.2.1 (hc.symm.trans hci)) hAB')
      · exact hdisj (hPdisj 3 _ (mem_of_mem_erase (hA.2.2.2.1 hci)) _ (mem_of_mem_erase (hB.2.2.2.1 (hc.symm.trans hci))) hAB')
      · exact hAB' ((hA.2.2.2.2.1 hci).trans (hB.2.2.2.2.1 (hc.symm.trans hci)).symm)
      · exact hAB' ((hA.2.2.2.2.2.1 hci).trans (hB.2.2.2.2.2.1 (hc.symm.trans hci)).symm)
      · exact hAB' ((hA.2.2.2.2.2.2 hci).trans (hB.2.2.2.2.2.2 (hc.symm.trans hci)).symm)
    let N : Fin 7 → Space := fun i =>
      match i with
      | ⟨0, _⟩ => {{u₁, u₂}, {v₀, b₀}}
      | ⟨1, _⟩ => {{v₀, u₁}}
      | ⟨2, _⟩ => {{v₀, u₂}}
      | ⟨3, _⟩ => {{u₁, m1}, {u₂, m2}, {v₀, m3}}
      | ⟨4, _⟩ => {{u₂, p2}, {v₀, p3}}
      | ⟨5, _⟩ => {{u₁, q1}, {v₀, q3}}
      | ⟨6, _⟩ => {{u₁, r1}, {u₂, r2}, {v₀, r3}}
    have hN_sub : ∀ i, N i ⊆ PSet L := by
      intro i e he; fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
      · rcases he with rfl | rfl; exact hp_u12; exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 b₀ hb0Q)
      · rw [he]; exact cone_pair_mem hsize hlin hcov hd0 hv01
      · rw [he]; exact cone_pair_mem hsize hlin hcov hd0 hv02
      · rcases he with rfl | rfl | rfl
        · exact hp_u1Q m1 hm1Q (hQB_not1 m1 hm1QB)
        · exact hp_u2Q m2 hm2Q (hQB_not2 m2 hm2QB)
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 m3 hm3Q)
      · rcases he with rfl | rfl
        · exact hp_u2Q p2 hp2Q (hQB_not2 p2 hp2QB)
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 p3 hp3Q)
      · rcases he with rfl | rfl
        · exact hp_u1Q q1 hq1Q (hQB_not1 q1 hq1QB)
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 q3 hq3Q)
      · rcases he with rfl | rfl | rfl
        · exact hp_u1Q r1 hr1Q (hQB_not1 r1 hr1QB)
        · exact hp_u2Q r2 hr2Q (hQB_not2 r2 hr2QB)
        · exact cone_pair_mem hsize hlin hcov hd0 (hQ_ne_v0 r3 hr3Q)
    have hN_match : ∀ i, ∀ e1 ∈ N i, ∀ e2 ∈ N i, e1 ≠ e2 → Disjoint e1 e2 := by
      intro i e1 he1 e2 he2 hne; fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he1 he2
      · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 b₀ hb0Q).symm hv02 (hQ_ne_u2 b₀ hb0Q).symm
        · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 b₀ hb0Q).symm hv02 (hQ_ne_u2 b₀ hb0Q).symm).symm
      · exact absurd (he1.trans he2.symm) hne
      · exact absurd (he1.trans he2.symm) hne
      · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne h12 (hQ_ne_u1 m2 hm2Q).symm (hQ_ne_u2 m1 hm1Q) hm12
        · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 m3 hm3Q).symm (hQ_ne_v0 m1 hm1Q) hm13
        · exact (disjoint_pair_of_ne h12 (hQ_ne_u1 m2 hm2Q).symm (hQ_ne_u2 m1 hm1Q) hm12).symm
        · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 m3 hm3Q).symm (hQ_ne_v0 m2 hm2Q) hm23
        · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 m3 hm3Q).symm (hQ_ne_v0 m1 hm1Q) hm13).symm
        · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 m3 hm3Q).symm (hQ_ne_v0 m2 hm2Q) hm23).symm
      · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 p3 hp3Q).symm (hQ_ne_v0 p2 hp2Q) (Ne.symm hp3_av)
        · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 p3 hp3Q).symm (hQ_ne_v0 p2 hp2Q) (Ne.symm hp3_av)).symm
      · rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 q3 hq3Q).symm (hQ_ne_v0 q1 hq1Q) (Ne.symm hq3_av.1)
        · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 q3 hq3Q).symm (hQ_ne_v0 q1 hq1Q) (Ne.symm hq3_av.1)).symm
      · rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
        all_goals try exact absurd rfl hne
        · exact disjoint_pair_of_ne h12 (hQ_ne_u1 r2 hr2Q).symm (hQ_ne_u2 r1 hr1Q) (Ne.symm hr2_av.2.2.2)
        · exact disjoint_pair_of_ne hv01 (hQ_ne_u1 r3 hr3Q).symm (hQ_ne_v0 r1 hr1Q) (Ne.symm hr3_av.2.2.2.1)
        · exact (disjoint_pair_of_ne h12 (hQ_ne_u1 r2 hr2Q).symm (hQ_ne_u2 r1 hr1Q) (Ne.symm hr2_av.2.2.2)).symm
        · exact disjoint_pair_of_ne hv02 (hQ_ne_u2 r3 hr3Q).symm (hQ_ne_v0 r2 hr2Q) (Ne.symm hr3_av.2.2.2.2)
        · exact (disjoint_pair_of_ne hv01 (hQ_ne_u1 r3 hr3Q).symm (hQ_ne_v0 r1 hr1Q) (Ne.symm hr3_av.2.2.2.1)).symm
        · exact (disjoint_pair_of_ne hv02 (hQ_ne_u2 r3 hr3Q).symm (hQ_ne_v0 r2 hr2Q) (Ne.symm hr3_av.2.2.2.2)).symm
    have hN_avoid : ∀ A : ↑(TSet L), ∀ e ∈ N (c A), Disjoint A.1 e := by
      intro A e he
      have hv0A : v₀ ∉ A.1 := fun h => by
        have := hv₀ A.1 (mem_filter.mp A.2).1 h; have := triple_card_eq3 hmax A.2; omega
      have hA := hc_mem A
      generalize hci : c A = ci
      fin_cases ci <;> rw [hci] at he <;> simp only [N, mem_insert, mem_singleton] at he
      · have hA0 := hA.1 hci
        have hdisjB := hPdisj 0 A.1 (mem_of_mem_erase hA0) B hBP0 (mem_erase.mp hA0).1
        rcases he with rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hP0er_TQ hA0) h)).2 (by simp [U])
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hP0er_TQ hA0) h)).2 (by simp [U])
        · exact hv0A
        · exact fun h => disjoint_left.mp hdisjB h hb0B
      · rw [he, disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hv0A
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPi_TQ 1 (by decide) (hA.2.1 hci)) h)).2 (by simp [U])
      · rw [he, disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hv0A
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPi_TQ 2 (by decide) (hA.2.2.1 hci)) h)).2 (by simp [U])
      · have hA3 := hA.2.2.2.1 hci
        have hdisjA := hPdisj 3 A.1 (mem_of_mem_erase hA3) M₁ hM1P3 (mem_erase.mp hA3).1
        rcases he with rfl | rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPi_TQ 3 (by decide) (mem_of_mem_erase hA3)) h)).2 (by simp [U])
        · exact fun h => disjoint_left.mp hdisjA h hm1M1
        · exact fun h => (mem_sdiff.mp (hTQ_inQ A.1 (hPi_TQ 3 (by decide) (mem_of_mem_erase hA3)) h)).2 (by simp [U])
        · exact fun h => disjoint_left.mp hdisjA h hm2M1
        · exact hv0A
        · exact fun h => disjoint_left.mp hdisjA h hm3M1
      · rw [hA.2.2.2.2.1 hci]
        rcases he with rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with hx | hx <;> rw [hx]
        · exact hu2_nt1
        · exact hQB_not1 p2 hp2QB
        · exact hA.2.2.2.2.1 hci ▸ hv0A
        · exact hQB_not1 p3 hp3QB
      · rw [hA.2.2.2.2.2.1 hci]
        rcases he with rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with hx | hx <;> rw [hx]
        · exact hu1_nt2
        · exact hQB_not2 q1 hq1QB
        · exact hA.2.2.2.2.2.1 hci ▸ hv0A
        · exact hQB_not2 q3 hq3QB
      · rw [hA.2.2.2.2.2.2 hci]
        rcases he with rfl | rfl | rfl <;> rw [disjoint_right] <;> intro x hx <;>
          simp only [mem_insert, mem_singleton] at hx <;> rcases hx with hx | hx <;> rw [hx]
        · exact fun h => hQ_ne_u1 u₁ (hM1_subQ h) rfl
        · exact hr1_nM1
        · exact fun h => hQ_ne_u2 u₂ (hM1_subQ h) rfl
        · exact hr2_nM1
        · exact fun h => hQ_ne_v0 v₀ (hM1_subQ h) rfl
        · exact (mem_sdiff.mp hr3_m).2
    have hN_unique : ∀ i j : Fin 7, i ≠ j → Disjoint (N i) (N j) := by
      let owner (e : Block) : Fin 7 :=
        if v₀ ∈ e then
          if b₀ ∈ e then 0 else if u₁ ∈ e then 1 else if u₂ ∈ e then 2 else
          if m3 ∈ e then 3 else if p3 ∈ e then 4 else if q3 ∈ e then 5 else 6
        else if u₁ ∈ e then
          if u₂ ∈ e then 0 else if m1 ∈ e then 3 else if q1 ∈ e then 5 else 6
        else
          if m2 ∈ e then 3 else if p2 ∈ e then 4 else 6
      have hmp (x y z : Point) : z ∈ ({x, y} : Block) ↔ z = x ∨ z = y := by simp
      have hown : ∀ i : Fin 7, ∀ e ∈ N i, owner e = i := by
        intro i e he; fin_cases i <;> simp only [N, mem_insert, mem_singleton] at he
        · rcases he with rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hv02 h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]; rfl
        · rw [he]; simp only [owner, hmp, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hQ_ne_v0 b₀ hb0Q h; exact hQ_ne_u1 b₀ hb0Q h)]; rfl
        · rw [he]; simp only [owner, hmp, true_or, or_true, ↓reduceIte]
          rw [if_neg (by rintro (h | h); exact hQ_ne_v0 b₀ hb0Q h; exact hQ_ne_u2 b₀ hb0Q h),
            if_neg (by rintro (h | h); exact hv01 h; exact h12 h)]; rfl
        · rcases he with rfl | rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 m1 hm1Q h.symm),
              if_neg (by rintro (h | h); exact h12 h.symm; exact hQ_ne_u2 m1 hm1Q h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 m2 hm2Q h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 m2 hm2Q h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hQ_ne_v0 b₀ hb0Q h; exact hb0m3 h),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 m3 hm3Q h.symm),
              if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 m3 hm3Q h.symm)]; rfl
        · rcases he with rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 p2 hp2Q h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 p2 hp2Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u2 m2 hm2Q h; exact hp2_av h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hQ_ne_v0 b₀ hb0Q h; exact hQB_ne_B p3 hp3QB b₀ hb0B h.symm),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 p3 hp3Q h.symm),
              if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 p3 hp3Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 m3 hm3Q h; exact hQB_ne_B p3 hp3QB m3 hm3B h.symm)]; rfl
        · rcases he with rfl | rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 q1 hq1Q h.symm),
              if_neg (by rintro (h | h); exact h12 h.symm; exact hQ_ne_u2 q1 hq1Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u1 m1 hm1Q h; exact hq1_av h.symm)]; rfl
          · simp only [owner, hmp, true_or, or_true, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hQ_ne_v0 b₀ hb0Q h; exact hQB_ne_B q3 hq3QB b₀ hb0B h.symm),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 q3 hq3Q h.symm),
              if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 q3 hq3Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 m3 hm3Q h; exact hQB_ne_B q3 hq3QB m3 hm3B h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 p3 hp3Q h; exact hq3_av.2 h.symm)]; rfl
        · rcases he with rfl | rfl | rfl
          · simp only [owner, hmp, true_or, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv01 h.symm; exact hQ_ne_v0 r1 hr1Q h.symm),
              if_neg (by rintro (h | h); exact h12 h.symm; exact hQ_ne_u2 r1 hr1Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u1 m1 hm1Q h; exact hr1_av.1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u1 q1 hq1Q h; exact hr1_av.2.2 h.symm)]; rfl
          · simp only [owner, hmp, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hv02 h.symm; exact hQ_ne_v0 r2 hr2Q h.symm),
              if_neg (by rintro (h | h); exact h12 h; exact hQ_ne_u1 r2 hr2Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u2 m2 hm2Q h; exact hr2_av.2.1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_u2 p2 hp2Q h; exact hr2_av.2.2.1 h.symm)]; rfl
          · simp only [owner, hmp, true_or, ↓reduceIte]
            rw [if_neg (by rintro (h | h); exact hQ_ne_v0 b₀ hb0Q h; exact hr3_av.1 h.symm),
              if_neg (by rintro (h | h); exact hv01 h; exact hQ_ne_u1 r3 hr3Q h.symm),
              if_neg (by rintro (h | h); exact hv02 h; exact hQ_ne_u2 r3 hr3Q h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 m3 hm3Q h; exact hne_M1 r3 hr3_m m3 hm3M1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 p3 hp3Q h; exact hr3_av.2.1 h.symm),
              if_neg (by rintro (h | h); exact hQ_ne_v0 q3 hq3Q h; exact hr3_av.2.2.1 h.symm)]; rfl
      intro i j hij; rw [disjoint_left]; intro e hei hej
      exact hij ((hown i e hei).symm.trans (hown j e hej))
    have hdeg_le4 : ∀ v, v ∉ B.erase m3 → deg (PSet L \ Absorbed N) v ≤ 4 := by
      intro v hv
      have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
      by_cases hv0 : v = v₀
      · subst v
        let S7 : Space := {({v₀, b₀} : Block), ({v₀, u₁} : Block), ({v₀, u₂} : Block), ({v₀, m3} : Block), ({v₀, p3} : Block), ({v₀, q3} : Block), ({v₀, r3} : Block)}
        have h7 : S7.card = 7 := by
          have pne := fun {x y : Point} (hx : x ≠ v₀) (hy : y ≠ v₀) (hxy : x ≠ y) => pair_ne_of_left_eq hx hy hxy
          rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_v0 b₀ hb0Q) hv01 (hQ_ne_u1 b₀ hb0Q), pne (hQ_ne_v0 b₀ hb0Q) hv02 (hQ_ne_u2 b₀ hb0Q), pne (hQ_ne_v0 b₀ hb0Q) (hQ_ne_v0 m3 hm3Q) hb0m3, pne (hQ_ne_v0 b₀ hb0Q) (hQ_ne_v0 p3 hp3Q) (hQB_ne_B p3 hp3QB b₀ hb0B).symm, pne (hQ_ne_v0 b₀ hb0Q) (hQ_ne_v0 q3 hq3Q) (hQB_ne_B q3 hq3QB b₀ hb0B).symm, pne (hQ_ne_v0 b₀ hb0Q) (hQ_ne_v0 r3 hr3Q) (Ne.symm hr3_av.1)⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv01 hv02 h12, pne hv01 (hQ_ne_v0 m3 hm3Q) (hQ_ne_u1 m3 hm3Q).symm, pne hv01 (hQ_ne_v0 p3 hp3Q) (hQ_ne_u1 p3 hp3Q).symm, pne hv01 (hQ_ne_v0 q3 hq3Q) (hQ_ne_u1 q3 hq3Q).symm, pne hv01 (hQ_ne_v0 r3 hr3Q) (hQ_ne_u1 r3 hr3Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne hv02 (hQ_ne_v0 m3 hm3Q) (hQ_ne_u2 m3 hm3Q).symm, pne hv02 (hQ_ne_v0 p3 hp3Q) (hQ_ne_u2 p3 hp3Q).symm, pne hv02 (hQ_ne_v0 q3 hq3Q) (hQ_ne_u2 q3 hq3Q).symm, pne hv02 (hQ_ne_v0 r3 hr3Q) (hQ_ne_u2 r3 hr3Q).symm⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_v0 m3 hm3Q) (hQ_ne_v0 p3 hp3Q) (hQB_ne_B p3 hp3QB m3 hm3B).symm, pne (hQ_ne_v0 m3 hm3Q) (hQ_ne_v0 q3 hq3Q) (hQB_ne_B q3 hq3QB m3 hm3B).symm, pne (hQ_ne_v0 m3 hm3Q) (hQ_ne_v0 r3 hr3Q) (hne_M1 r3 hr3_m m3 hm3M1).symm⟩),
            card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_v0 p3 hp3Q) (hQ_ne_v0 q3 hq3Q) (Ne.symm hq3_av.2), pne (hQ_ne_v0 p3 hp3Q) (hQ_ne_v0 r3 hr3Q) (Ne.symm hr3_av.2.1)⟩),
            card_insert_of_notMem (by simp only [mem_singleton]; exact pne (hQ_ne_v0 q3 hq3Q) (hQ_ne_v0 r3 hr3Q) (Ne.symm hr3_av.2.2.1)),
            card_singleton]
        have hle := deg_sdiff_ge_of_edges hN_sub v₀ (E' := S7)
          (by intro e he; simp only [S7, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨4, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
              · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
          (by intro e he; simp only [S7, mem_insert, mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        rw [h7] at hle; omega
      · by_cases hv1 : v = u₁
        · subst v
          let S5 : Space := {({u₁, u₂} : Block), ({v₀, u₁} : Block), ({u₁, m1} : Block), ({u₁, q1} : Block), ({u₁, r1} : Block)}
          have h5 : S5.card = 5 := by
            have pne := fun {x y : Point} (hx : x ≠ u₁) (hy : y ≠ u₁) (hxy : x ≠ y) => pair_ne_of_left_eq hx hy hxy
            have hvu : ∀ x : Point, x ≠ v₀ → ({u₁, x} : Block) ≠ {v₀, u₁} := fun x hx =>
              (pair_ne_of_disj_pt hv01.symm hx.symm).symm
            rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨hvu u₂ hv02, pne h12.symm (hQ_ne_u1 m1 hm1Q) (hQ_ne_u2 m1 hm1Q).symm, pne h12.symm (hQ_ne_u1 q1 hq1Q) (hQ_ne_u2 q1 hq1Q).symm, pne h12.symm (hQ_ne_u1 r1 hr1Q) (hQ_ne_u2 r1 hr1Q).symm⟩),
              card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨(hvu m1 (hQ_ne_v0 m1 hm1Q)).symm, (hvu q1 (hQ_ne_v0 q1 hq1Q)).symm, (hvu r1 (hQ_ne_v0 r1 hr1Q)).symm⟩),
              card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_u1 m1 hm1Q) (hQ_ne_u1 q1 hq1Q) (Ne.symm hq1_av), pne (hQ_ne_u1 m1 hm1Q) (hQ_ne_u1 r1 hr1Q) (Ne.symm hr1_av.1)⟩),
              card_insert_of_notMem (by simp only [mem_singleton]; exact pne (hQ_ne_u1 q1 hq1Q) (hQ_ne_u1 r1 hr1Q) (Ne.symm hr1_av.2.2)),
              card_singleton]
          have hle := deg_sdiff_ge_of_edges hN_sub u₁ (E' := S5)
            (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl
                · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨1, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨5, mem_univ _, by simp [N]⟩
                · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
            (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                rcases he with rfl | rfl | rfl | rfl | rfl <;> simp)
          rw [h5] at hle; omega
        · by_cases hv2 : v = u₂
          · subst v
            let S5 : Space := {({u₁, u₂} : Block), ({v₀, u₂} : Block), ({u₂, m2} : Block), ({u₂, p2} : Block), ({u₂, r2} : Block)}
            have h5 : S5.card = 5 := by
              have pne := fun {x y : Point} (hx : x ≠ u₂) (hy : y ≠ u₂) (hxy : x ≠ y) => pair_ne_of_left_eq hx hy hxy
              have hnl : ∀ x y : Point, x ≠ u₂ → x ≠ y → ({x, u₂} : Block) ≠ {u₂, y} := fun x y hx hxy => pair_ne_of_disj_pt hx hxy
              rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pair_ne_of_disj_pt hv01 h12, hnl u₁ m2 h12 (hQ_ne_u1 m2 hm2Q).symm, hnl u₁ p2 h12 (hQ_ne_u1 p2 hp2Q).symm, hnl u₁ r2 h12 (hQ_ne_u1 r2 hr2Q).symm⟩),
                card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨hnl v₀ m2 hv02.symm (hQ_ne_v0 m2 hm2Q).symm, hnl v₀ p2 hv02.symm (hQ_ne_v0 p2 hp2Q).symm, hnl v₀ r2 hv02.symm (hQ_ne_v0 r2 hr2Q).symm⟩),
                card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; refine ⟨pne (hQ_ne_u2 m2 hm2Q) (hQ_ne_u2 p2 hp2Q) (Ne.symm hp2_av), pne (hQ_ne_u2 m2 hm2Q) (hQ_ne_u2 r2 hr2Q) (Ne.symm hr2_av.2.1)⟩),
                card_insert_of_notMem (by simp only [mem_singleton]; exact pne (hQ_ne_u2 p2 hp2Q) (hQ_ne_u2 r2 hr2Q) (Ne.symm hr2_av.2.2.1)),
                card_singleton]
            have hle := deg_sdiff_ge_of_edges hN_sub u₂ (E' := S5)
              (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl
                  · exact mem_biUnion.mpr ⟨0, mem_univ _, by simp [N]⟩
                  · exact mem_biUnion.mpr ⟨2, mem_univ _, by simp [N]⟩
                  · exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩
                  · exact mem_biUnion.mpr ⟨4, mem_univ _, by simp [N]⟩
                  · exact mem_biUnion.mpr ⟨6, mem_univ _, by simp [N]⟩)
              (by intro e he; simp only [S5, mem_insert, mem_singleton] at he
                  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp)
            rw [h5] at hle; omega
          · have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ v⟩, by simp [U, hv1, hv2]⟩
            by_cases hvm3 : v = m3
            · subst v
              have h3 : 3 ≤ deg (TSet L) m3 := (hB_deg3 m3 hm3B).symm.le.trans (card_le_card (filter_subset_filter _ hTQ_sub))
              have hle := deg_sdiff_ge_of_edges hN_sub m3 (E' := {({v₀, m3} : Block)})
                (by intro e he; rw [mem_singleton.mp he]; exact mem_biUnion.mpr ⟨3, mem_univ _, by simp [N]⟩)
                (by intro e he; rw [mem_singleton.mp he]; simp)
              rw [card_singleton] at hle; omega
            · have hvnotB : v ∉ B := fun h => hv (mem_erase.mpr ⟨hvm3, h⟩)
              have h4 := hQ_notB_deg4 v hvQ hvnotB
              have hle : deg (PSet L \ Absorbed N) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
              omega
    have hdeg_le5 : ∀ v, deg (PSet L \ Absorbed N) v ≤ 5 := by
      intro v
      by_cases hv : v ∈ B.erase m3
      · have hdt := deg_pair_add_two_triple hsize hlin hcov hmax v
        have h3 : 3 ≤ deg (TSet L) v := (hB_deg3 v (mem_of_mem_erase hv)).symm.le.trans (card_le_card (filter_subset_filter _ hTQ_sub))
        have hle : deg (PSet L \ Absorbed N) v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
        omega
      · exact (hdeg_le4 v hv).trans (by decide)
    exact color_of_simple_seed hsize (by decide) hc_prop
      (Compatible.mk hN_sub hN_match hN_avoid hN_unique) hdeg_le5
      (fun S hS hne => forest_of_card_le_two (by
        have hsub : S ⊆ B.erase m3 := fun x hx => by
          by_contra hnot
          have hx5 : deg (PSet L \ Absorbed N) x = 5 := (mem_filter.mp (hS hx)).2
          have := hdeg_le4 x hnot; omega
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hm3B, hB3])) hne
        (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2))


end E19H2H4H3Shared

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro L v₀ hbase hrigid
  obtain ⟨hsize, hlin, hcov, hmax, hv₀, _, hm12, hm13⟩ := hbase
  rcases hrigid with
    ⟨hm, u₁, u₂, u₃, hu1, hu2, hu3, h12, h13, h23, hd1, hd2, hd3, ht0, hTQ⟩ |
    ⟨hm, u₁, u₂, u₃, hu1, hu2, hu3, h12, h13, h23, hd1, hd2, hd3, hTQ⟩ |
    ⟨u₁, u₂, hu1, hu2, h12, hd1, hd2, hTQ⟩
  · exact E19H2H4H3Shared.solve_n3_eq_8_I3 hsize hlin hcov hmax hv₀ hm hu1 hu2 hu3 h12 h13 h23 hd1 hd2 hd3 ht0 hTQ
  · exact E19H2H4H3Shared.solve_n3_eq_8_112 hsize hlin hcov hmax hv₀ hm hu1 hu2 hu3 h12 h13 h23 hd1 hd2 hd3 hTQ
  · exact E19H2H4H3Shared.solve_n3_eq_11_on_9 hsize hlin hcov hmax hv₀ hm12 hm13 hu1 hu2 h12 hd1 hd2 hTQ
