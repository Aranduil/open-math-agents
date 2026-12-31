import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
/-! Reduction P4.H3.R1.H3.R1.H1.R1.H2.R1: split |S7| >= 3 into 6 cert leaves + absorb_one_block. -/

open private Point Block Space pairs large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadFrame.linear QuadFrame.maxSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V I B S Paint Proper Triples Pairs PairDegree Assign Valid remaining
  rdeg phi used tc pc ac td pd balScore csz cblk
  nb mem_nb nb_card pair2 ends mem_pair_ne
  free_disj_of_rem swap_rdeg_ge mem_tc mem_pc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

open private IsMatchIn IsForestOn deg_in_eq_nb_inter absorb_one_block not_self_nb
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1

open scoped BigOperators
open Finset

namespace E19K6H1_H2R1

open E19K6 E19K6H1

private lemma three_hall_match {A0 A1 A2 : B}
    (h0 : 1 ≤ A0.card) (h1 : 1 ≤ A1.card) (h2 : 1 ≤ A2.card)
    (h01 : 2 ≤ (A0 ∪ A1).card) (h02 : 2 ≤ (A0 ∪ A2).card) (h12 : 2 ≤ (A1 ∪ A2).card)
    (h012 : 3 ≤ (A0 ∪ A1 ∪ A2).card) :
    ∃ t0 t1 t2 : V, t0 ≠ t1 ∧ t0 ≠ t2 ∧ t1 ≠ t2 ∧ t0 ∈ A0 ∧ t1 ∈ A1 ∧ t2 ∈ A2 := by
  classical
  have hex01 : ∃ t0 ∈ A0, ∃ t1 ∈ A1, t0 ≠ t1 := by
    by_contra hall; push Not at hall
    obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A0.card)
    have hsub : A0 ∪ A1 ⊆ {a0} := fun x hx => by
      simp only [mem_singleton]
      obtain ⟨a1, ha1⟩ := card_pos.mp (by omega : 0 < A1.card)
      rcases mem_union.mp hx with hx0 | hx1
      · exact (hall x hx0 a1 ha1).trans (hall a0 ha0 a1 ha1).symm
      · exact (hall a0 ha0 x hx1).symm
    have := card_le_card hsub; simp at this; omega
  obtain ⟨t0, ht0, t1, ht1, h01ne⟩ := hex01
  by_cases h2out : ∃ t2 ∈ A2, t2 ≠ t0 ∧ t2 ≠ t1
  · obtain ⟨t2, ht2, h20, h21⟩ := h2out
    exact ⟨t0, t1, t2, h01ne, h20.symm, h21.symm, ht0, ht1, ht2⟩
  · push Not at h2out
    have h2sub : A2 ⊆ {t0, t1} := fun x hx => by
      simp only [mem_insert, mem_singleton]
      by_cases h : x = t0; exact Or.inl h; exact Or.inr (h2out x hx h)
    have hne3 : ((A0 ∪ A1) \ {t0, t1}).Nonempty := by
      apply card_pos.mp
      have hsub : A0 ∪ A1 ∪ A2 ⊆ ((A0 ∪ A1) \ {t0, t1}) ∪ {t0, t1} := fun x hx => by
        by_cases hm : x ∈ ({t0, t1} : B)
        · exact mem_union_right _ hm
        · rcases mem_union.mp hx with h01' | h2'
          · exact mem_union_left _ (mem_sdiff.mpr ⟨h01', hm⟩)
          · exact (hm (h2sub h2')).elim
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      rw [card_pair h01ne] at hle; omega
    obtain ⟨ts, hts⟩ := hne3
    obtain ⟨hts01, htsnot⟩ := mem_sdiff.mp hts
    have hts0 : ts ≠ t0 := fun h => htsnot (by simp [h])
    have hts1 : ts ≠ t1 := fun h => htsnot (by simp [h])
    rcases mem_union.mp hts01 with htsA0 | htsA1
    · by_cases ht0A2 : t0 ∈ A2
      · exact ⟨ts, t1, t0, hts1, hts0, h01ne.symm, htsA0, ht1, ht0A2⟩
      · have ht1A2 : t1 ∈ A2 := by
          obtain ⟨a2, ha2⟩ := card_pos.mp (by omega : 0 < A2.card)
          have := h2sub ha2; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl; exact (ht0A2 ha2).elim; exact ha2
        have hA1_ne : (A1 \ {t1}).Nonempty := by
          apply card_pos.mp
          have hsub : A1 ∪ A2 ⊆ (A1 \ {t1}) ∪ {t1} := fun x hx => by
            by_cases hx1 : x = t1; exact mem_union_right _ (by simp [hx1])
            rcases mem_union.mp hx with hxA1 | hxA2
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hxA1, by simp [hx1]⟩)
            · have := h2sub hxA2; simp only [mem_insert, mem_singleton] at this
              rcases this with rfl | rfl; exact (ht0A2 hxA2).elim; exact (hx1 rfl).elim
          have hle := (card_le_card hsub).trans (card_union_le _ _); simp at hle; omega
        obtain ⟨t1', ht1'⟩ := hA1_ne
        obtain ⟨ht1'A1, ht1'ne1⟩ := mem_sdiff.mp ht1'; simp only [mem_singleton] at ht1'ne1
        by_cases h10 : t1' = t0
        · exact ⟨ts, t0, t1, hts0, hts1, h01ne, htsA0, h10 ▸ ht1'A1, ht1A2⟩
        · exact ⟨t0, t1', t1, fun h => h10 h.symm, h01ne, ht1'ne1, ht0, ht1'A1, ht1A2⟩
    · by_cases ht1A2 : t1 ∈ A2
      · exact ⟨t0, ts, t1, hts0.symm, h01ne, hts1, ht0, htsA1, ht1A2⟩
      · have ht0A2 : t0 ∈ A2 := by
          obtain ⟨a2, ha2⟩ := card_pos.mp (by omega : 0 < A2.card)
          have := h2sub ha2; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl; exact ha2; exact (ht1A2 ha2).elim
        have hA0_ne : (A0 \ {t0}).Nonempty := by
          apply card_pos.mp
          have hsub : A0 ∪ A2 ⊆ (A0 \ {t0}) ∪ {t0} := fun x hx => by
            by_cases hx0 : x = t0; exact mem_union_right _ (by simp [hx0])
            rcases mem_union.mp hx with hxA0 | hxA2
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hxA0, by simp [hx0]⟩)
            · have := h2sub hxA2; simp only [mem_insert, mem_singleton] at this
              rcases this with rfl | rfl; exact (hx0 rfl).elim; exact (ht1A2 hxA2).elim
          have hle := (card_le_card hsub).trans (card_union_le _ _); simp at hle; omega
        obtain ⟨t0', ht0'⟩ := hA0_ne
        obtain ⟨ht0'A0, ht0'ne0⟩ := mem_sdiff.mp ht0'; simp only [mem_singleton] at ht0'ne0
        by_cases h01' : t0' = t1
        · exact ⟨t1, ts, t0, hts1.symm, h01ne.symm, hts0, h01' ▸ ht0'A0, htsA1, ht0A2⟩
        · exact ⟨t0', t1, t0, h01', ht0'ne0, h01ne.symm, ht0'A0, ht1, ht0A2⟩

private lemma isMatchIn_three {E : S} {R : B} {a0 a1 a2 b0 b1 b2 : V}
    (he0 : ({a0, b0} : B) ∈ E) (he1 : ({a1, b1} : B) ∈ E) (he2 : ({a2, b2} : B) ∈ E)
    (ha0 : a0 ∈ R) (ha1 : a1 ∈ R) (ha2 : a2 ∈ R)
    (hb0 : b0 ∈ R) (hb1 : b1 ∈ R) (hb2 : b2 ∈ R)
    (h01a : a0 ≠ a1) (h02a : a0 ≠ a2) (h12a : a1 ≠ a2)
    (h01b : b0 ≠ b1) (h02b : b0 ≠ b2) (h12b : b1 ≠ b2)
    (hab : ∀ x ∈ ({a0, a1, a2} : B), ∀ y ∈ ({b0, b1, b2} : B), x ≠ y) :
    IsMatchIn E R {({a0, b0} : B), ({a1, b1} : B), ({a2, b2} : B)} := by
  have hd01 : Disjoint ({a0, b0} : B) ({a1, b1} : B) := disjoint_left.mpr fun z hz0 hz1 => by
    simp only [mem_insert, mem_singleton] at hz0 hz1
    rcases hz0 with h0 | h0 <;> rcases hz1 with h1 | h1
    · exact h01a (h0.symm.trans h1)
    · exact hab a0 (by simp) b1 (by simp) (h0.symm.trans h1)
    · exact hab a1 (by simp) b0 (by simp) (h1.symm.trans h0)
    · exact h01b (h0.symm.trans h1)
  have hd02 : Disjoint ({a0, b0} : B) ({a2, b2} : B) := disjoint_left.mpr fun z hz0 hz2 => by
    simp only [mem_insert, mem_singleton] at hz0 hz2
    rcases hz0 with h0 | h0 <;> rcases hz2 with h2 | h2
    · exact h02a (h0.symm.trans h2)
    · exact hab a0 (by simp) b2 (by simp) (h0.symm.trans h2)
    · exact hab a2 (by simp) b0 (by simp) (h2.symm.trans h0)
    · exact h02b (h0.symm.trans h2)
  have hd12 : Disjoint ({a1, b1} : B) ({a2, b2} : B) := disjoint_left.mpr fun z hz1 hz2 => by
    simp only [mem_insert, mem_singleton] at hz1 hz2
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
    · exact h12a (h1.symm.trans h2)
    · exact hab a1 (by simp) b2 (by simp) (h1.symm.trans h2)
    · exact hab a2 (by simp) b1 (by simp) (h2.symm.trans h1)
    · exact h12b (h1.symm.trans h2)
  refine ⟨?_, ?_, ?_⟩
  · intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl <;> assumption
  · intro e he z hz; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hz <;> rcases hz with rfl | rfl <;> assumption
  · intro e he f hf hef; simp only [mem_insert, mem_singleton] at he hf
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
    · exact (hef rfl).elim
    · exact hd01
    · exact hd02
    · exact hd01.symm
    · exact (hef rfl).elim
    · exact hd12
    · exact hd02.symm
    · exact hd12.symm
    · exact (hef rfl).elim

private lemma pairDegree_sdiff_two {E F : S} {v : V} {e1 e2 : B}
    (he1E : e1 ∈ E) (he2E : e2 ∈ E) (he1F : e1 ∈ F) (he2F : e2 ∈ F)
    (hv1 : v ∈ e1) (hv2 : v ∈ e2) (hne : e1 ≠ e2) :
    PairDegree (E \ F) v + 2 ≤ PairDegree E v := by
  have hsub : ({e1, e2} : S) ∪ ((E \ F).filter fun e => v ∈ e) ⊆ E.filter fun e => v ∈ e := fun e he => by
    rcases mem_union.mp he with h12 | hrest
    · simp only [mem_insert, mem_singleton] at h12
      rcases h12 with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
    · obtain ⟨heEF, hve⟩ := mem_filter.mp hrest
      exact mem_filter.mpr ⟨(mem_sdiff.mp heEF).1, hve⟩
  have hdisj : Disjoint ({e1, e2} : S) ((E \ F).filter fun e => v ∈ e) := disjoint_left.mpr fun e h12 hrest => by
    have hnotF := (mem_sdiff.mp (mem_filter.mp hrest).1).2
    simp only [mem_insert, mem_singleton] at h12
    rcases h12 with rfl | rfl <;> exact hnotF (by assumption)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_pair hne] at hle
  change 2 + PairDegree (E \ F) v ≤ PairDegree E v at hle; omega

end E19K6H1_H2R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1

open E19K6 E19K6H1 E19K6H1_H2R1

def H1 : Prop :=
  (∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    (∀ (A' : Assign), Valid c A' → (∀ D, Valid c D → phi M A' ≤ phi M D) → (∀ v : V, rdeg M A' v ≤ 7) →
      ∀ (a b d : V), a ≠ b → a ≠ d → b ≠ d → rdeg M A' a = 7 → rdeg M A' b = 7 → rdeg M A' d = 7 →
      ∀ i0 : I, i0 ∉ used c A' a → i0 ∉ used c A' b → i0 ∉ used c A' d → False) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 x2 : V), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
    rdeg M A x0 = 7 → rdeg M A x1 = 7 → rdeg M A x2 = 7 →
    nb (remaining M A) x1 ≠ nb (remaining M A) x0 → False) ∧
  (∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    ∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A)

def H2 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    (∀ (A' : Assign), Valid c A' → (∀ D, Valid c D → phi M A' ≤ phi M D) → (∀ v : V, rdeg M A' v ≤ 7) →
      ∀ (a b d : V), a ≠ b → a ≠ d → b ≠ d → rdeg M A' a = 7 → rdeg M A' b = 7 → rdeg M A' d = 7 →
      ∀ i0 : I, i0 ∉ used c A' a → i0 ∉ used c A' b → i0 ∉ used c A' d → False) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 x2 : V), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
    rdeg M A x0 = 7 → rdeg M A x1 = 7 → rdeg M A x2 = 7 →
    nb (remaining M A) x1 = nb (remaining M A) x0 →
    nb (remaining M A) x2 = nb (remaining M A) x0 → False

def H3 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 x2 : V), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
    rdeg M A x0 = 7 → rdeg M A x1 = 7 → rdeg M A x2 = 7 →
    ∀ (i0 : I), i0 ∉ used c A x0 → i0 ∉ used c A x1 → i0 ∉ used c A x2 →
    ∀ (y : V), ({x0, y} : B) ∈ remaining M A → rdeg M A y ≤ 4

def H4 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 x2 : V), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
    rdeg M A x0 = 7 → rdeg M A x1 = 7 → rdeg M A x2 = 7 →
    ∀ (i0 : I), i0 ∉ used c A x0 → i0 ∉ used c A x1 → i0 ∉ used c A x2 →
    (∀ y : V, (({x0, y} : B) ∈ remaining M A ∨ ({x1, y} : B) ∈ remaining M A ∨ ({x2, y} : B) ∈ remaining M A) → rdeg M A y ≤ 4) →
    ∀ (r : V), r ≠ x0 → r ≠ x1 → r ≠ x2 →
    ({x0, r} : B) ∉ remaining M A → ({x1, r} : B) ∉ remaining M A → ({x2, r} : B) ∉ remaining M A →
    rdeg M A r ≤ 5

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  classical
  intro h1_both h2 h3all h5 L M hL hM _ _ c hc _ A hA hmin hle7 hind hS7ge3
  rcases h1_both with ⟨h1, h6⟩
  -- First prove hno_common for ANY valid optimal A' with rdeg ≤ 7!
  have hno_common : ∀ (A' : Assign), Valid c A' → (∀ D, Valid c D → phi M A' ≤ phi M D) → (∀ v : V, rdeg M A' v ≤ 7) →
      ∀ (x0 x1 x2 : V), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
      rdeg M A' x0 = 7 → rdeg M A' x1 = 7 → rdeg M A' x2 = 7 →
      ∀ i0 : I, i0 ∉ used c A' x0 → i0 ∉ used c A' x1 → i0 ∉ used c A' x2 → False := by
    intro A' hA' hmin' hle7' x0 x1 x2 h01 h02 h12 hr0 hr1 hr2 i0 hi0_0 hi0_1 hi0_2
    have hind' := h6 L M hL hM c hc A' hA' hmin' hle7'
    let N0 := nb (remaining M A') x0
    let N1 := nb (remaining M A') x1
    let N2 := nb (remaining M A') x2
    let N := N0 ∪ N1 ∪ N2
    let X3 : B := {x0, x1, x2}
    let R : B := univ \ (X3 ∪ N)
    have h2rem : ∀ e ∈ remaining M A', e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
    have hN0c : N0.card = 7 := by dsimp only [N0]; rw [nb_card (E := remaining M A') h2rem]; exact hr0
    have hN1c : N1.card = 7 := by dsimp only [N1]; rw [nb_card (E := remaining M A') h2rem]; exact hr1
    have hN2c : N2.card = 7 := by dsimp only [N2]; rw [nb_card (E := remaining M A') h2rem]; exact hr2
    have hX3c : X3.card = 3 := by simp [X3, h01, h02, h12]
    have hdisj_X3_N : Disjoint X3 N := disjoint_left.mpr fun z hzX hzN => by
      have hrz : rdeg M A' z = 7 := by
        simp only [X3, mem_insert, mem_singleton] at hzX
        rcases hzX with rfl | rfl | rfl <;> assumption
      simp only [N, N0, N1, N2, mem_union, mem_nb] at hzN
      rcases hzN with (h | h) | h
      · exact hind' x0 z hr0 hrz h
      · exact hind' x1 z hr1 hrz h
      · exact hind' x2 z hr2 hrz h
    have hN_ge7 : 7 ≤ N.card := hN0c ▸ card_le_card (subset_union_left.trans subset_union_left)
    have hR_add : R.card + 3 + N.card = 12 := by
      have h1' := card_sdiff_add_card_eq_card (subset_univ (X3 ∪ N))
      rw [card_union_of_disjoint hdisj_X3_N, hX3c, card_univ, Fintype.card_fin] at h1'
      change R.card + (3 + N.card) = 12 at h1'; omega
    have hR_le2 : R.card ≤ 2 := by omega
    have hN_le9 : N.card ≤ 9 := by omega
    have hN_le4 : ∀ y ∈ N, rdeg M A' y ≤ 4 := fun y hy => by
      have hstep : ∀ (a b d : V), a ≠ b → a ≠ d → b ≠ d →
          rdeg M A' a = 7 → rdeg M A' b = 7 → rdeg M A' d = 7 →
          i0 ∉ used c A' a → i0 ∉ used c A' b → i0 ∉ used c A' d →
          ({a, y} : B) ∈ remaining M A' → rdeg M A' y ≤ 4 := fun a b d hab had hbd hra hrb hrd hia hib hid hay => by
        exact h3all L M hL hM c hc A' hA' hmin' hle7' hind' a b d hab had hbd hra hrb hrd i0 hia hib hid y hay
      simp only [N, N0, N1, N2, mem_union, mem_nb] at hy
      rcases hy with (h | h) | h
      · exact hstep x0 x1 x2 h01 h02 h12 hr0 hr1 hr2 hi0_0 hi0_1 hi0_2 h
      · exact hstep x1 x0 x2 h01.symm h12 h02 hr1 hr0 hr2 hi0_1 hi0_0 hi0_2 h
      · exact hstep x2 x0 x1 h02.symm h12.symm h01 hr2 hr0 hr1 hi0_2 hi0_0 hi0_1 h
    have hR_le5 : ∀ r ∈ R, rdeg M A' r ≤ 5 := fun r hr => by
      have hnot : r ∉ X3 ∪ N := (mem_sdiff.mp hr).2
      have hrX : r ∉ X3 := fun h => hnot (mem_union_left _ h)
      have hrN : r ∉ N := fun h => hnot (mem_union_right _ h)
      have hr0' : r ≠ x0 := fun h => hrX (by simp [X3, h])
      have hr1' : r ≠ x1 := fun h => hrX (by simp [X3, h])
      have hr2' : r ≠ x2 := fun h => hrX (by simp [X3, h])
      have hn0 : ({x0, r} : B) ∉ remaining M A' := fun h => hrN (mem_union_left _ (mem_union_left _ (mem_nb.mpr h)))
      have hn1 : ({x1, r} : B) ∉ remaining M A' := fun h => hrN (mem_union_left _ (mem_union_right _ (mem_nb.mpr h)))
      have hn2 : ({x2, r} : B) ∉ remaining M A' := fun h => hrN (mem_union_right _ (mem_nb.mpr h))
      exact h5 L M hL hM c hc A' hA' hmin' hle7' hind' x0 x1 x2 h01 h02 h12 hr0 hr1 hr2 i0 hi0_0 hi0_1 hi0_2
        (fun y hy => hN_le4 y (by simp only [N, N0, N1, N2, mem_union, mem_nb]; rcases hy with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h))
        r hr0' hr1' hr2' hn0 hn1 hn2
    have hN_tc : ∀ y ∈ N, i0 ∈ tc c y := fun y hy => by
      have hex_x : ∃ x ∈ X3, ({x, y} : B) ∈ remaining M A' ∧ rdeg M A' x = 7 ∧ i0 ∉ used c A' x := by
        simp only [N, N0, N1, N2, mem_union, mem_nb] at hy
        rcases hy with (h | h) | h
        · exact ⟨x0, by simp [X3], h, hr0, hi0_0⟩
        · exact ⟨x1, by simp [X3], h, hr1, hi0_1⟩
        · exact ⟨x2, by simp [X3], h, hr2, hi0_2⟩
      obtain ⟨x, _, hxy, hrx, hix⟩ := hex_x
      have hused : i0 ∈ used c A' y := by
        have hdisj := free_disj_of_rem hA' hmin' hxy
        by_contra hnot; exact disjoint_left.mp hdisj (mem_sdiff.mpr ⟨mem_univ _, hix⟩) (mem_sdiff.mpr ⟨mem_univ _, hnot⟩)
      rcases mem_union.mp hused with htc | hpc
      · exact htc
      · exfalso
        obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hpc
        obtain ⟨z, hyz, hpeq⟩ := ends (pair2 (hA'.1 p hpA).1) hyp
        have hpeq' : (({y, z} : B), i0) ∈ A' := by
          have : p = ({y, z}, i0) := Prod.ext hpeq hpi; rwa [← this]
        have hrg := swap_rdeg_ge hA' hmin' hxy hpeq' hix
        have hrz6 : 6 ≤ rdeg M A' z := by omega
        by_cases hzN : z ∈ N
        · have := hN_le4 z hzN; omega
        · by_cases hzX : z ∈ X3
          · have hiz : i0 ∈ used c A' z := mem_union_right _ (mem_pc.mpr ⟨_, hpeq', by simp, rfl⟩)
            simp only [X3, mem_insert, mem_singleton] at hzX
            rcases hzX with rfl | rfl | rfl <;> exact (by assumption : i0 ∉ used c A' _) hiz
          · have hzR : z ∈ R := mem_sdiff.mpr ⟨mem_univ _, fun hm => by rcases mem_union.mp hm with h | h; exact hzX h; exact hzN h⟩
            have := hR_le5 z hzR; omega
    have hblk_disj_X3 : ∀ b ∈ cblk c i0, Disjoint b.1 X3 := fun b hb => disjoint_right.mpr fun x hxX hxb => by
      have hix : i0 ∈ used c A' x := mem_union_left _ (mem_tc.mpr ⟨b, hxb, (mem_filter.mp hb).2⟩)
      simp only [X3, mem_insert, mem_singleton] at hxX
      rcases hxX with rfl | rfl | rfl <;> exact (by assumption : i0 ∉ used c A' _) hix
    have hex_T_sub : ∃ T ∈ cblk c i0, T.1 ⊆ N := by
      let BR := (cblk c i0).filter fun b => (b.1 ∩ R).Nonempty
      have hBR_le : BR.card ≤ R.card := by
        have hf : ∀ b ∈ BR, ∃ r ∈ R, r ∈ b.1 := fun b hb => by
          obtain ⟨r, hr⟩ := (mem_filter.mp hb).2; exact ⟨r, (mem_inter.mp hr).2, (mem_inter.mp hr).1⟩
        choose f hfR hfb using hf
        have hinj : Set.InjOn (fun b : ↑(Triples M) => if h : b ∈ BR then f b h else x0) (BR : Set ↑(Triples M)) := by
          intro a ha b hb hab
          dsimp only at hab
          rw [dif_pos (mem_coe.mp ha), dif_pos (mem_coe.mp hb)] at hab
          by_contra hne
          exact hc a b hne ⟨f a (mem_coe.mp ha), mem_inter.mpr ⟨hfb a (mem_coe.mp ha), hab ▸ hfb b (mem_coe.mp hb)⟩⟩
            ((mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2.trans (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2.symm)
        have hsub : BR.image (fun b => if h : b ∈ BR then f b h else x0) ⊆ R := fun r hr => by
          obtain ⟨b, hb, rfl⟩ := mem_image.mp hr; rw [dif_pos hb]; exact hfR b hb
        exact (card_image_of_injOn hinj).symm ▸ card_le_card hsub
      have hcov_le : (BR.biUnion fun b => b.1 ∩ N).card ≤ 6 := by
        have h1' := card_biUnion_le (s := BR) (t := fun b : ↑(Triples M) => b.1 ∩ N)
        have h2' : ∀ b ∈ BR, (b.1 ∩ N).card ≤ 3 := fun b hb => by
          obtain ⟨r, hr⟩ := (mem_filter.mp hb).2
          have hrb := (mem_inter.mp hr).1; have hrR := (mem_inter.mp hr).2
          have hrN : r ∉ N := fun hm => (mem_sdiff.mp hrR).2 (mem_union_right _ hm)
          have hsub : b.1 ∩ N ⊆ b.1.erase r := fun z hz => mem_erase.mpr ⟨fun h => hrN (h ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩
          have hle4 := QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1)
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hrb]; omega)
        have h3' := (sum_le_sum h2').trans (by rw [sum_const, smul_eq_mul]; omega : ∑ _ ∈ BR, 3 ≤ 6)
        exact h1'.trans h3'
      have hne : (N \ BR.biUnion fun b => b.1 ∩ N).Nonempty := by
        apply card_pos.mp
        have h1' := card_sdiff_add_card_inter N (BR.biUnion fun b => b.1 ∩ N)
        have h2' := card_le_card (inter_subset_right (s₁ := N) (s₂ := BR.biUnion fun b => b.1 ∩ N))
        omega
      obtain ⟨ys, hys⟩ := hne
      obtain ⟨hysN, hysNot⟩ := mem_sdiff.mp hys
      obtain ⟨T, hysT, hcT⟩ := mem_tc.mp (hN_tc ys hysN)
      have hTblk : T ∈ cblk c i0 := mem_filter.mpr ⟨mem_attach _ _, hcT⟩
      refine ⟨T, hTblk, fun z hzT => ?_⟩
      by_contra hzNotN
      have hzNotX : z ∉ X3 := fun h => disjoint_left.mp (hblk_disj_X3 T hTblk) hzT h
      have hzR : z ∈ R := mem_sdiff.mpr ⟨mem_univ _, fun hm => by rcases mem_union.mp hm with h | h; exact hzNotX h; exact hzNotN h⟩
      have hTBR : T ∈ BR := mem_filter.mpr ⟨hTblk, ⟨z, mem_inter.mpr ⟨hzT, hzR⟩⟩⟩
      exact hysNot (mem_biUnion.mpr ⟨T, hTBR, mem_inter.mpr ⟨hysT, hysN⟩⟩)
    obtain ⟨T1, hT1blk, hT1sub⟩ := hex_T_sub
    have hex_good_T : ∃ T ∈ cblk c i0, T.1 ⊆ N ∧
        ∃ t0 t1 t2 : V, t0 ≠ t1 ∧ t0 ≠ t2 ∧ t1 ≠ t2 ∧
        t0 ∈ T.1 ∧ t1 ∈ T.1 ∧ t2 ∈ T.1 ∧
        ({x0, t0} : B) ∈ remaining M A' ∧ ({x1, t1} : B) ∈ remaining M A' ∧ ({x2, t2} : B) ∈ remaining M A' := by
      have hcard_inter : ∀ (T : ↑(Triples M)), T.1 ⊆ N → ∀ (Ni : B), Ni ⊆ N → Ni.card = 7 → 1 ≤ (T.1 ∩ Ni).card := fun T hT Ni hNi hNic => by
        have h1' := card_sdiff_add_card_inter T.1 Ni
        have hsub : T.1 \ Ni ⊆ N \ Ni := sdiff_subset_sdiff hT (Subset.refl _)
        have h2' := card_le_card hsub
        have h3' := card_sdiff_add_card_eq_card hNi
        have hT3 := (mem_filter.mp T.2).2
        omega
      have hA0_ge1 := hcard_inter T1 hT1sub N0 (subset_union_left.trans subset_union_left) hN0c
      have hA1_ge1 := hcard_inter T1 hT1sub N1 (subset_union_right.trans subset_union_left) hN1c
      have hA2_ge1 := hcard_inter T1 hT1sub N2 subset_union_right hN2c
      have h012_eq : (T1.1 ∩ N0) ∪ (T1.1 ∩ N1) ∪ (T1.1 ∩ N2) = T1.1 := by
        ext z; simp only [mem_union, mem_inter]
        refine ⟨fun h => by rcases h with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h, fun hz => ?_⟩
        have hzN := hT1sub hz; simp only [N, mem_union] at hzN
        rcases hzN with (h | h) | h
        · exact Or.inl (Or.inl ⟨hz, h⟩)
        · exact Or.inl (Or.inr ⟨hz, h⟩)
        · exact Or.inr ⟨hz, h⟩
      have h012_ge3 : 3 ≤ ((T1.1 ∩ N0) ∪ (T1.1 ∩ N1) ∪ (T1.1 ∩ N2)).card := by rw [h012_eq]; exact (mem_filter.mp T1.2).2
      by_cases hhall : 2 ≤ ((T1.1 ∩ N0) ∪ (T1.1 ∩ N1)).card ∧ 2 ≤ ((T1.1 ∩ N0) ∪ (T1.1 ∩ N2)).card ∧ 2 ≤ ((T1.1 ∩ N1) ∪ (T1.1 ∩ N2)).card
      · obtain ⟨t0, t1, t2, ht01, ht02, ht12, h0, h1', h2'⟩ := three_hall_match hA0_ge1 hA1_ge1 hA2_ge1 hhall.1 hhall.2.1 hhall.2.2 h012_ge3
        exact ⟨T1, hT1blk, hT1sub, t0, t1, t2, ht01, ht02, ht12,
          (mem_inter.mp h0).1, (mem_inter.mp h1').1, (mem_inter.mp h2').1,
          mem_nb.mp (mem_inter.mp h0).2, mem_nb.mp (mem_inter.mp h1').2, mem_nb.mp (mem_inter.mp h2').2⟩
      · have hbad : ∀ (Na Nb Nc : B), Na ⊆ N → Nb ⊆ N → Nc ⊆ N → Na.card = 7 → Nb.card = 7 → Nc.card = 7 →
            ((T1.1 ∩ Na) ∪ (T1.1 ∩ Nb)).card ≤ 1 →
            ∃ T2 ∈ cblk c i0, T2.1 ⊆ N ∧ T2.1 ⊆ Na ∧ T2.1 ⊆ Nb ∧ 1 ≤ (T2.1 ∩ Nc).card := fun Na Nb Nc hNa hNb hNc hNac hNbc hNcc hle1 => by
          have hsdiff_ge2 : 2 ≤ (T1.1 \ (Na ∪ Nb)).card := by
            have heq : T1.1 ∩ (Na ∪ Nb) = (T1.1 ∩ Na) ∪ (T1.1 ∩ Nb) := inter_union_distrib_left T1.1 Na Nb
            have h1' := card_sdiff_add_card_inter T1.1 (Na ∪ Nb)
            have hT3 := (mem_filter.mp T1.2).2; rw [heq] at h1'; omega
          have hsub_a : T1.1 \ (Na ∪ Nb) ⊆ N \ Na := fun z hz => by
            obtain ⟨hzT, hzn⟩ := mem_sdiff.mp hz
            exact mem_sdiff.mpr ⟨hT1sub hzT, fun ha => hzn (mem_union_left _ ha)⟩
          have hsub_b : T1.1 \ (Na ∪ Nb) ⊆ N \ Nb := fun z hz => by
            obtain ⟨hzT, hzn⟩ := mem_sdiff.mp hz
            exact mem_sdiff.mpr ⟨hT1sub hzT, fun hb => hzn (mem_union_right _ hb)⟩
          have hNa_diff : (N \ Na).card + 7 = N.card := by have := card_sdiff_add_card_eq_card hNa; omega
          have hNb_diff : (N \ Nb).card + 7 = N.card := by have := card_sdiff_add_card_eq_card hNb; omega
          have hle_a := card_le_card hsub_a; have hle_b := card_le_card hsub_b
          have hN9 : N.card = 9 := by omega
          have hR0 : R = ∅ := card_eq_zero.mp (by omega)
          have heq_a : T1.1 \ (Na ∪ Nb) = N \ Na := eq_of_subset_of_card_le hsub_a (by omega)
          have heq_b : T1.1 \ (Na ∪ Nb) = N \ Nb := eq_of_subset_of_card_le hsub_b (by omega)
          have hne_out : (N \ T1.1).Nonempty := by
            apply card_pos.mp
            have h1' := card_sdiff_add_card_eq_card hT1sub
            have h4' := QuadFrame.maxSize hL T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1)
            omega
          obtain ⟨y2, hy2⟩ := hne_out
          obtain ⟨hy2N, hy2not⟩ := mem_sdiff.mp hy2
          obtain ⟨T2, hy2T2, hcT2⟩ := mem_tc.mp (hN_tc y2 hy2N)
          have hT2blk : T2 ∈ cblk c i0 := mem_filter.mpr ⟨mem_attach _ _, hcT2⟩
          have hT2ne : T2 ≠ T1 := fun h => hy2not (h ▸ hy2T2)
          have hT2disj : Disjoint T2.1 T1.1 := disjoint_left.mpr fun z hz2 hz1 =>
            hc T2 T1 hT2ne ⟨z, mem_inter.mpr ⟨hz2, hz1⟩⟩ (hcT2.trans (mem_filter.mp hT1blk).2.symm)
          have hT2subN : T2.1 ⊆ N := fun z hz => by
            by_contra hzNotN
            have hzNotX : z ∉ X3 := fun h => disjoint_left.mp (hblk_disj_X3 T2 hT2blk) hz h
            have hzR : z ∈ R := mem_sdiff.mpr ⟨mem_univ _, fun hm => by rcases mem_union.mp hm with h | h; exact hzNotX h; exact hzNotN h⟩
            rw [hR0] at hzR; exact notMem_empty _ hzR
          have hT2a : T2.1 ⊆ Na := fun z hz => by
            by_contra hna
            have hzdiff : z ∈ N \ Na := mem_sdiff.mpr ⟨hT2subN hz, hna⟩
            rw [← heq_a] at hzdiff
            exact disjoint_left.mp hT2disj hz (mem_sdiff.mp hzdiff).1
          have hT2b : T2.1 ⊆ Nb := fun z hz => by
            by_contra hnb
            have hzdiff : z ∈ N \ Nb := mem_sdiff.mpr ⟨hT2subN hz, hnb⟩
            rw [← heq_b] at hzdiff
            exact disjoint_left.mp hT2disj hz (mem_sdiff.mp hzdiff).1
          exact ⟨T2, hT2blk, hT2subN, hT2a, hT2b, hcard_inter T2 hT2subN Nc hNc hNcc⟩
        have hpick : ∀ (T2 : ↑(Triples M)) (Nc : B), 1 ≤ (T2.1 ∩ Nc).card →
            ∃ ta tb tc : V, ta ≠ tb ∧ ta ≠ tc ∧ tb ≠ tc ∧ ta ∈ T2.1 ∧ tb ∈ T2.1 ∧ tc ∈ T2.1 ∧ tc ∈ Nc := fun T2 Nc hge1 => by
          obtain ⟨tc, htc⟩ := card_pos.mp (by omega : 0 < (T2.1 ∩ Nc).card)
          have htcT := (mem_inter.mp htc).1; have htcN := (mem_inter.mp htc).2
          have her : 2 ≤ (T2.1.erase tc).card := by rw [card_erase_of_mem htcT]; have := (mem_filter.mp T2.2).2; omega
          obtain ⟨ta, hta, tb, htb, hab⟩ := one_lt_card.mp (by omega : 1 < (T2.1.erase tc).card)
          exact ⟨ta, tb, tc, hab, (mem_erase.mp hta).1, (mem_erase.mp htb).1,
            (mem_erase.mp hta).2, (mem_erase.mp htb).2, htcT, htcN⟩
        have hN0sub : N0 ⊆ N := subset_union_left.trans subset_union_left
        have hN1sub : N1 ⊆ N := subset_union_right.trans subset_union_left
        have hN2sub : N2 ⊆ N := subset_union_right
        by_cases hc01 : ((T1.1 ∩ N0) ∪ (T1.1 ∩ N1)).card ≤ 1
        · obtain ⟨T2, hT2blk, hT2N, hT20, hT21, hT22⟩ := hbad N0 N1 N2 hN0sub hN1sub hN2sub hN0c hN1c hN2c hc01
          obtain ⟨t0, t1, t2, h01', h02', h12', ht0, ht1, ht2, ht2N⟩ := hpick T2 N2 hT22
          exact ⟨T2, hT2blk, hT2N, t0, t1, t2, h01', h02', h12', ht0, ht1, ht2,
            mem_nb.mp (hT20 ht0), mem_nb.mp (hT21 ht1), mem_nb.mp ht2N⟩
        · by_cases hc02 : ((T1.1 ∩ N0) ∪ (T1.1 ∩ N2)).card ≤ 1
          · obtain ⟨T2, hT2blk, hT2N, hT20, hT22, hT21⟩ := hbad N0 N2 N1 hN0sub hN2sub hN1sub hN0c hN2c hN1c hc02
            obtain ⟨t0, t2, t1, h02', h01', h21', ht0, ht2, ht1, ht1N⟩ := hpick T2 N1 hT21
            exact ⟨T2, hT2blk, hT2N, t0, t1, t2, h01', h02', h21'.symm, ht0, ht1, ht2,
              mem_nb.mp (hT20 ht0), mem_nb.mp ht1N, mem_nb.mp (hT22 ht2)⟩
          · have hc12 : ((T1.1 ∩ N1) ∪ (T1.1 ∩ N2)).card ≤ 1 := by omega
            obtain ⟨T2, hT2blk, hT2N, hT21, hT22, hT20⟩ := hbad N1 N2 N0 hN1sub hN2sub hN0sub hN1c hN2c hN0c hc12
            obtain ⟨t1, t2, t0, h12', h10', h20', ht1, ht2, ht0, ht0N⟩ := hpick T2 N0 hT20
            exact ⟨T2, hT2blk, hT2N, t0, t1, t2, h10'.symm, h20'.symm, h12', ht0, ht1, ht2,
              mem_nb.mp ht0N, mem_nb.mp (hT21 ht1), mem_nb.mp (hT22 ht2)⟩
    obtain ⟨T, hTblk, hTsub, t0, t1, t2, ht01, ht02, ht12, ht0T, ht1T, ht2T, he0T, he1T, he2T⟩ := hex_good_T
    have hT_le4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
    have hNi_sdiff_ge3 : ∀ Ni : B, Ni.card = 7 → 3 ≤ (Ni \ T.1).card := fun Ni hNic => by
      have h1' := card_sdiff_add_card_inter Ni T.1
      have h2' := card_le_card (inter_subset_right (s₁ := Ni) (s₂ := T.1))
      omega
    obtain ⟨m0, hm0⟩ := card_pos.mp (by have := hNi_sdiff_ge3 N0 hN0c; omega : 0 < (N0 \ T.1).card)
    obtain ⟨m1, hm1⟩ := card_pos.mp (by
      have h1' := hNi_sdiff_ge3 N1 hN1c
      have h3' : (N1 \ T.1).card - 1 ≤ ((N1 \ T.1).erase m0).card := by
        by_cases hm : m0 ∈ N1 \ T.1; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      omega : 0 < ((N1 \ T.1).erase m0).card)
    obtain ⟨m2, hm2⟩ := card_pos.mp (by
      have h1' := hNi_sdiff_ge3 N2 hN2c
      have ha : (N2 \ T.1).card - 1 ≤ ((N2 \ T.1).erase m0).card := by
        by_cases hm : m0 ∈ N2 \ T.1; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      have hb : ((N2 \ T.1).erase m0).card - 1 ≤ (((N2 \ T.1).erase m0).erase m1).card := by
        by_cases hm : m1 ∈ (N2 \ T.1).erase m0; rw [card_erase_of_mem hm]; rw [erase_eq_of_notMem hm]; omega
      omega : 0 < (((N2 \ T.1).erase m0).erase m1).card)
    have hm0N : m0 ∈ N0 := (mem_sdiff.mp hm0).1
    have hm0nT : m0 ∉ T.1 := (mem_sdiff.mp hm0).2
    have hm1_ne0 : m1 ≠ m0 := (mem_erase.mp hm1).1
    have hm1N : m1 ∈ N1 := (mem_sdiff.mp (mem_erase.mp hm1).2).1
    have hm1nT : m1 ∉ T.1 := (mem_sdiff.mp (mem_erase.mp hm1).2).2
    have hm2_ne1 : m2 ≠ m1 := (mem_erase.mp hm2).1
    have hm2_ne0 : m2 ≠ m0 := (mem_erase.mp (mem_erase.mp hm2).2).1
    have hm2N : m2 ∈ N2 := (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hm2).2).2).1
    have hm2nT : m2 ∉ T.1 := (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hm2).2).2).2
    let Mi0 : S := {({x0, t0} : B), ({x1, t1} : B), ({x2, t2} : B)}
    let M6 : S := {({x0, m0} : B), ({x1, m1} : B), ({x2, m2} : B)}
    have hX3_notT : ∀ x ∈ X3, x ∉ T.1 := fun x hx hxT => disjoint_left.mp hdisj_X3_N hx (hTsub hxT)
    have hMi0 : IsMatchIn (remaining M A') univ Mi0 := isMatchIn_three he0T he1T he2T
      (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)
      h01 h02 h12 ht01 ht02 ht12 fun x hx y hy hxy => by
        have hyN : y ∈ N := by
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> exact hTsub (by assumption)
        exact disjoint_left.mp hdisj_X3_N hx (hxy ▸ hyN)
    have hMi0_ok : ∀ e ∈ Mi0, ∀ v ∈ e, v ∈ T.1 ∨ i0 ∉ used c A' v := fun e he v hv => by
      simp only [Mi0, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hv <;> rcases hv with rfl | rfl
      · exact Or.inr hi0_0
      · exact Or.inl ht0T
      · exact Or.inr hi0_1
      · exact Or.inl ht1T
      · exact Or.inr hi0_2
      · exact Or.inl ht2T
    have hM6 : IsMatchIn (remaining M A') (univ \ T.1) M6 := isMatchIn_three
      (mem_nb.mp hm0N) (mem_nb.mp hm1N) (mem_nb.mp hm2N)
      (mem_sdiff.mpr ⟨mem_univ _, hX3_notT x0 (by simp [X3])⟩)
      (mem_sdiff.mpr ⟨mem_univ _, hX3_notT x1 (by simp [X3])⟩)
      (mem_sdiff.mpr ⟨mem_univ _, hX3_notT x2 (by simp [X3])⟩)
      (mem_sdiff.mpr ⟨mem_univ _, hm0nT⟩) (mem_sdiff.mpr ⟨mem_univ _, hm1nT⟩) (mem_sdiff.mpr ⟨mem_univ _, hm2nT⟩)
      h01 h02 h12 hm1_ne0.symm hm2_ne0.symm hm2_ne1.symm fun x hx y hy hxy => by
        have hyN : y ∈ N := by
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact mem_union_left _ (mem_union_left _ hm0N)
          · exact mem_union_left _ (mem_union_right _ hm1N)
          · exact mem_union_right _ hm2N
        exact disjoint_left.mp hdisj_X3_N hx (hxy ▸ hyN)
    let E' := remaining M A' \ (Mi0 ∪ M6)
    have hdeg_le : ∀ v : V, PairDegree E' v ≤ rdeg M A' v := fun v =>
      card_le_card (filter_subset_filter _ sdiff_subset)
    have hdeg_le5 : ∀ v : V, PairDegree E' v ≤ 5 := fun v => by
      by_cases hvN : v ∈ N
      · exact (hdeg_le v).trans ((hN_le4 v hvN).trans (by decide))
      · by_cases hvR : v ∈ R
        · exact (hdeg_le v).trans (hR_le5 v hvR)
        · have hvX : v ∈ X3 := by
            by_contra hnot
            exact hvR (mem_sdiff.mpr ⟨mem_univ _, fun hm => by rcases mem_union.mp hm with h | h; exact hnot h; exact hvN h⟩)
          simp only [X3, mem_insert, mem_singleton] at hvX
          rcases hvX with hv | hv | hv
          · rw [hv]
            have hne : ({x0, t0} : B) ≠ ({x0, m0} : B) := fun h => by
              have : t0 ∈ ({x0, m0} : B) := h ▸ (by simp)
              simp only [mem_insert, mem_singleton] at this
              rcases this with h0 | h1'
              · exact hX3_notT x0 (by simp [X3]) (h0 ▸ ht0T)
              · exact hm0nT (h1' ▸ ht0T)
            have h2' := pairDegree_sdiff_two (F := Mi0 ∪ M6) (v := x0) he0T (mem_nb.mp hm0N)
              (mem_union_left _ (by simp [Mi0])) (mem_union_right _ (by simp [M6])) (by simp) (by simp) hne
            change PairDegree E' x0 + 2 ≤ rdeg M A' x0 at h2'; omega
          · rw [hv]
            have hne : ({x1, t1} : B) ≠ ({x1, m1} : B) := fun h => by
              have : t1 ∈ ({x1, m1} : B) := h ▸ (by simp)
              simp only [mem_insert, mem_singleton] at this
              rcases this with h0 | h1'
              · exact hX3_notT x1 (by simp [X3]) (h0 ▸ ht1T)
              · exact hm1nT (h1' ▸ ht1T)
            have h2' := pairDegree_sdiff_two (F := Mi0 ∪ M6) (v := x1) he1T (mem_nb.mp hm1N)
              (mem_union_left _ (by simp [Mi0])) (mem_union_right _ (by simp [M6])) (by simp) (by simp) hne
            change PairDegree E' x1 + 2 ≤ rdeg M A' x1 at h2'; omega
          · rw [hv]
            have hne : ({x2, t2} : B) ≠ ({x2, m2} : B) := fun h => by
              have : t2 ∈ ({x2, m2} : B) := h ▸ (by simp)
              simp only [mem_insert, mem_singleton] at this
              rcases this with h0 | h1'
              · exact hX3_notT x2 (by simp [X3]) (h0 ▸ ht2T)
              · exact hm2nT (h1' ▸ ht2T)
            have h2' := pairDegree_sdiff_two (F := Mi0 ∪ M6) (v := x2) he2T (mem_nb.mp hm2N)
              (mem_union_left _ (by simp [Mi0])) (mem_union_right _ (by simp [M6])) (by simp) (by simp) hne
            change PairDegree E' x2 + 2 ≤ rdeg M A' x2 at h2'; omega
    have hfor : IsForestOn E' (univ.filter fun v => PairDegree E' v = 5) := by
      intro X hXsub hXne
      obtain ⟨v, hvX⟩ := hXne
      have h2E' : ∀ e ∈ E', e.card = 2 := fun e he => h2rem e (mem_sdiff.mp he).1
      refine ⟨v, hvX, ?_⟩
      rw [deg_in_eq_nb_inter h2E' hvX]
      have hX_notN : ∀ z ∈ X, z ∉ N := fun z hz hzN => by
        have hz5 : PairDegree E' z = 5 := (mem_filter.mp (hXsub hz)).2
        have := (hdeg_le z).trans (hN_le4 z hzN); omega
      by_cases hvX3 : v ∈ X3
      · have hemp : nb E' v ∩ X = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
          obtain ⟨hunb, huX⟩ := mem_inter.mp hu
          have hrem : ({v, u} : B) ∈ remaining M A' := (mem_sdiff.mp (mem_nb.mp hunb)).1
          have huN : u ∈ N := by
            simp only [X3, mem_insert, mem_singleton] at hvX3
            rcases hvX3 with rfl | rfl | rfl
            · exact mem_union_left _ (mem_union_left _ (mem_nb.mpr hrem))
            · exact mem_union_left _ (mem_union_right _ (mem_nb.mpr hrem))
            · exact mem_union_right _ (mem_nb.mpr hrem)
          exact hX_notN u huX huN
        rw [hemp]; simp
      · have hvR : v ∈ R := mem_sdiff.mpr ⟨mem_univ _, fun hm => by
          rcases mem_union.mp hm with h | h; exact hvX3 h; exact hX_notN v hvX h⟩
        have hsub : nb E' v ∩ X ⊆ R.erase v := fun u hu => by
          obtain ⟨hunb, huX⟩ := mem_inter.mp hu
          have hrem : ({v, u} : B) ∈ remaining M A' := (mem_sdiff.mp (mem_nb.mp hunb)).1
          have huv : u ≠ v := fun h => by subst h; exact not_self_nb h2rem _ (mem_nb.mpr hrem)
          have huNotX3 : u ∉ X3 := fun huX3 => by
            have hvN : v ∈ N := by
              rw [Finset.pair_comm] at hrem
              simp only [X3, mem_insert, mem_singleton] at huX3
              rcases huX3 with rfl | rfl | rfl
              · exact mem_union_left _ (mem_union_left _ (mem_nb.mpr hrem))
              · exact mem_union_left _ (mem_union_right _ (mem_nb.mpr hrem))
              · exact mem_union_right _ (mem_nb.mpr hrem)
            exact hX_notN v hvX hvN
          have huR : u ∈ R := mem_sdiff.mpr ⟨mem_univ _, fun hm => by
            rcases mem_union.mp hm with h | h; exact huNotX3 h; exact hX_notN u huX h⟩
          exact mem_erase.mpr ⟨huv, huR⟩
        have hle := card_le_card hsub; rw [card_erase_of_mem hvR] at hle; omega
    exact absorb_one_block hM hc hA' hTblk hMi0 hMi0_ok hM6 hdeg_le5 hfor
  -- Now pick 3 distinct vertices x0, x1, x2 in S7(A) and apply H1 or H2!
  let S7 := univ.filter fun v : V => rdeg M A v = 7
  obtain ⟨x0, hx0S, x1, hx1S, x2, hx2S, h01, h02, h12⟩ := Finset.two_lt_card.mp (by dsimp only [S7]; omega : 2 < S7.card)
  have hr0 : rdeg M A x0 = 7 := (mem_filter.mp hx0S).2
  have hr1 : rdeg M A x1 = 7 := (mem_filter.mp hx1S).2
  have hr2 : rdeg M A x2 = 7 := (mem_filter.mp hx2S).2
  by_cases h10 : nb (remaining M A) x1 ≠ nb (remaining M A) x0
  · exact h1 L M hL hM c hc hno_common A hA hmin hle7 hind x0 x1 x2 h01 h02 h12 hr0 hr1 hr2 h10
  · push Not at h10
    by_cases h20 : nb (remaining M A) x2 ≠ nb (remaining M A) x0
    · exact h1 L M hL hM c hc hno_common A hA hmin hle7 hind x0 x2 x1 h02 h01 h12.symm hr0 hr2 hr1 h20
    · push Not at h20
      exact h2 L M hL hM c hc hno_common A hA hmin hle7 hind x0 x1 x2 h01 h02 h12 hr0 hr1 hr2 h10 h20

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
