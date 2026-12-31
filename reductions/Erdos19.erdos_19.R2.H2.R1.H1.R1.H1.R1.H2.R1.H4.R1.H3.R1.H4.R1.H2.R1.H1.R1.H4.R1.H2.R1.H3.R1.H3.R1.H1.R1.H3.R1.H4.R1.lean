import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
/-! Reduction P4.H3.R1.H3.R1.H1.R1.H3.R1.H4.R1: split |Y5| >= 3 into 4 cert leaves. -/

open private QuadFrame QuadCore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V I B S Paint Proper Assign Valid remaining rdeg phi used nb mem_nb nb_card pair2
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

open Finset

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1

open E19K6

-- H1: 3 distinct Y5 vertices in N0, all 3 also in N1 (c = 3: edge or indep)
def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 : V), x0 ≠ x1 → rdeg M A x0 = 7 → rdeg M A x1 = 7 →
    (∀ v : V, v ≠ x0 → v ≠ x1 → rdeg M A v ≤ 6) →
    ∀ (i0 : I), i0 ∉ used c A x0 → i0 ∉ used c A x1 →
    (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
    (univ.filter fun v : V => rdeg M A v = 6).card ≤ 2 →
    ∀ (y2 y3 y4 : V), y2 ≠ y3 → y2 ≠ y4 → y3 ≠ y4 →
    y2 ∈ nb (remaining M A) x0 → y3 ∈ nb (remaining M A) x0 → y4 ∈ nb (remaining M A) x0 →
    rdeg M A y2 = 5 → rdeg M A y3 = 5 → rdeg M A y4 = 5 →
    ({x1, y2} : B) ∈ remaining M A → ({x1, y3} : B) ∈ remaining M A → ({x1, y4} : B) ∈ remaining M A → False

-- H2: 3 distinct Y5 vertices in N0, at most 2 in N1 (c = 2, 1, 0)
def H2 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 : V), x0 ≠ x1 → rdeg M A x0 = 7 → rdeg M A x1 = 7 →
    (∀ v : V, v ≠ x0 → v ≠ x1 → rdeg M A v ≤ 6) →
    ∀ (i0 : I), i0 ∉ used c A x0 → i0 ∉ used c A x1 →
    (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
    (univ.filter fun v : V => rdeg M A v = 6).card ≤ 2 →
    ∀ (y2 y3 y4 : V), y2 ≠ y3 → y2 ≠ y4 → y3 ≠ y4 →
    y2 ∈ nb (remaining M A) x0 → y3 ∈ nb (remaining M A) x0 → y4 ∈ nb (remaining M A) x0 →
    rdeg M A y2 = 5 → rdeg M A y3 = 5 → rdeg M A y4 = 5 →
    ({x1, y4} : B) ∉ remaining M A → False

-- H3: 2 distinct Y5 vertices in N0 + 1 in N1 \ N0, at least 1 of the 2 in N1 (c = 2, 1)
def H3 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 : V), x0 ≠ x1 → rdeg M A x0 = 7 → rdeg M A x1 = 7 →
    (∀ v : V, v ≠ x0 → v ≠ x1 → rdeg M A v ≤ 6) →
    ∀ (i0 : I), i0 ∉ used c A x0 → i0 ∉ used c A x1 →
    (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
    ∀ (y2 y3 y9 : V), y2 ≠ y3 →
    y2 ∈ nb (remaining M A) x0 → y3 ∈ nb (remaining M A) x0 →
    y9 ∉ nb (remaining M A) x0 → y9 ∈ nb (remaining M A) x1 →
    rdeg M A y2 = 5 → rdeg M A y3 = 5 → rdeg M A y9 = 5 →
    ({x1, y2} : B) ∈ remaining M A → False

-- H4: 2 distinct Y5 vertices in N0 + 1 in N1 \ N0, neither of the 2 in N1 (c = 0)
def H4 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 : V), x0 ≠ x1 → rdeg M A x0 = 7 → rdeg M A x1 = 7 →
    (∀ v : V, v ≠ x0 → v ≠ x1 → rdeg M A v ≤ 6) →
    ∀ (i0 : I), i0 ∉ used c A x0 → i0 ∉ used c A x1 →
    (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
    ∀ (y2 y3 y9 : V), y2 ≠ y3 →
    y2 ∈ nb (remaining M A) x0 → y3 ∈ nb (remaining M A) x0 →
    y9 ∉ nb (remaining M A) x0 → y9 ∈ nb (remaining M A) x1 →
    rdeg M A y2 = 5 → rdeg M A y3 = 5 → rdeg M A y9 = 5 →
    ({x1, y2} : B) ∉ remaining M A → ({x1, y3} : B) ∉ remaining M A → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
  classical
  intro h1 h2 h3 h4 L M hL hM c hc A hA hmin hle7 hind x0 x1 h01 hr0 hr1 hle6 i0 hi0 hi1 hNle5 hS6le2
  by_contra hgt2
  let N0 := nb (remaining M A) x0
  let N1 := nb (remaining M A) x1
  let Y5 := (N0 ∪ N1).filter fun y => rdeg M A y = 5
  have hY3 : 3 ≤ Y5.card := by change ¬ (Y5.card ≤ 2) at hgt2; omega
  have hN0le5 : ∀ y ∈ N0, rdeg M A y ≤ 5 := fun y hy => hNle5 y (Or.inl (mem_nb.mp hy))
  have hN1le5 : ∀ y ∈ N1, rdeg M A y ≤ 5 := fun y hy => hNle5 y (Or.inr (mem_nb.mp hy))
  have hcase3 : ∀ (a b : V), a ≠ b → rdeg M A a = 7 → rdeg M A b = 7 →
      (∀ v : V, v ≠ a → v ≠ b → rdeg M A v ≤ 6) →
      i0 ∉ used c A a → i0 ∉ used c A b →
      (∀ y ∈ nb (remaining M A) a, rdeg M A y ≤ 5) →
      3 ≤ (Y5 ∩ nb (remaining M A) a).card → False := by
    intro a b hab hra hrb hle6' hia hib hNa5 h3a
    obtain ⟨y2, hy2, y3, hy3, y4, hy4, h23, h24, h34⟩ := Finset.two_lt_card.mp (by omega : 2 < (Y5 ∩ nb (remaining M A) a).card)
    have hr2 : rdeg M A y2 = 5 := (mem_filter.mp (mem_inter.mp hy2).1).2
    have hr3 : rdeg M A y3 = 5 := (mem_filter.mp (mem_inter.mp hy3).1).2
    have hr4 : rdeg M A y4 = 5 := (mem_filter.mp (mem_inter.mp hy4).1).2
    have h2a := (mem_inter.mp hy2).2; have h3a' := (mem_inter.mp hy3).2; have h4a := (mem_inter.mp hy4).2
    by_cases h4b : ({b, y4} : B) ∈ remaining M A
    · by_cases h3b : ({b, y3} : B) ∈ remaining M A
      · by_cases h2b : ({b, y2} : B) ∈ remaining M A
        · exact h1 L M hL hM c hc A hA hmin hle7 hind a b hab hra hrb hle6' i0 hia hib hNa5 hS6le2 y2 y3 y4 h23 h24 h34 h2a h3a' h4a hr2 hr3 hr4 h2b h3b h4b
        · exact h2 L M hL hM c hc A hA hmin hle7 hind a b hab hra hrb hle6' i0 hia hib hNa5 hS6le2 y3 y4 y2 h34 h23.symm h24.symm h3a' h4a h2a hr3 hr4 hr2 h2b
      · exact h2 L M hL hM c hc A hA hmin hle7 hind a b hab hra hrb hle6' i0 hia hib hNa5 hS6le2 y2 y4 y3 h24 h23 h34.symm h2a h4a h3a' hr2 hr4 hr3 h3b
    · exact h2 L M hL hM c hc A hA hmin hle7 hind a b hab hra hrb hle6' i0 hia hib hNa5 hS6le2 y2 y3 y4 h23 h24 h34 h2a h3a' h4a hr2 hr3 hr4 h4b
  by_cases h0_3 : 3 ≤ (Y5 ∩ N0).card
  · exact hcase3 x0 x1 h01 hr0 hr1 hle6 hi0 hi1 hN0le5 h0_3
  · by_cases h1_3 : 3 ≤ (Y5 ∩ N1).card
    · exact hcase3 x1 x0 h01.symm hr1 hr0 (fun v h1v h0v => hle6 v h0v h1v) hi1 hi0 hN1le5 h1_3
    · have hYsub : Y5 ⊆ (Y5 ∩ N0) ∪ (Y5 ∩ N1) := fun z hz => by
        rcases mem_union.mp (mem_filter.mp hz).1 with h0 | h1'
        · exact mem_union_left _ (mem_inter.mpr ⟨hz, h0⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hz, h1'⟩)
      have hcard_sum : Y5.card ≤ (Y5 ∩ N0).card + (Y5 ∩ N1).card := (card_le_card hYsub).trans (card_union_le _ _)
      have hcase21 : ∀ (a b : V), a ≠ b → rdeg M A a = 7 → rdeg M A b = 7 →
          (∀ v : V, v ≠ a → v ≠ b → rdeg M A v ≤ 6) →
          i0 ∉ used c A a → i0 ∉ used c A b →
          (∀ y ∈ nb (remaining M A) a, rdeg M A y ≤ 5) →
          (Y5 ∩ nb (remaining M A) a).card = 2 →
          (Y5 ⊆ nb (remaining M A) a ∪ nb (remaining M A) b) → False := by
        intro a b hab hra hrb hle6' hia hib hNa5 h2a hYab
        obtain ⟨y2, y3, h23, h23eq⟩ := card_eq_two.mp h2a
        have hy2 : y2 ∈ Y5 ∩ nb (remaining M A) a := by rw [h23eq]; simp
        have hy3 : y3 ∈ Y5 ∩ nb (remaining M A) a := by rw [h23eq]; simp
        have hne_out : (Y5 \ nb (remaining M A) a).Nonempty := by
          apply card_pos.mp; have := card_sdiff_add_card_inter Y5 (nb (remaining M A) a); omega
        obtain ⟨y9, hy9⟩ := hne_out
        have hy9Y := (mem_sdiff.mp hy9).1; have hy9na := (mem_sdiff.mp hy9).2
        have hy9b : y9 ∈ nb (remaining M A) b := by
          rcases mem_union.mp (hYab hy9Y) with ha | hb; exact (hy9na ha).elim; exact hb
        have hr2 : rdeg M A y2 = 5 := (mem_filter.mp (mem_inter.mp hy2).1).2
        have hr3 : rdeg M A y3 = 5 := (mem_filter.mp (mem_inter.mp hy3).1).2
        have hr9 : rdeg M A y9 = 5 := (mem_filter.mp hy9Y).2
        have h2a' := (mem_inter.mp hy2).2; have h3a' := (mem_inter.mp hy3).2
        by_cases h2b : ({b, y2} : B) ∈ remaining M A
        · exact h3 L M hL hM c hc A hA hmin hle7 hind a b hab hra hrb hle6' i0 hia hib hNa5 y2 y3 y9 h23 h2a' h3a' hy9na hy9b hr2 hr3 hr9 h2b
        · by_cases h3b : ({b, y3} : B) ∈ remaining M A
          · exact h3 L M hL hM c hc A hA hmin hle7 hind a b hab hra hrb hle6' i0 hia hib hNa5 y3 y2 y9 h23.symm h3a' h2a' hy9na hy9b hr3 hr2 hr9 h3b
          · exact h4 L M hL hM c hc A hA hmin hle7 hind a b hab hra hrb hle6' i0 hia hib hNa5 y2 y3 y9 h23 h2a' h3a' hy9na hy9b hr2 hr3 hr9 h2b h3b
      by_cases h0_2 : (Y5 ∩ N0).card = 2
      · exact hcase21 x0 x1 h01 hr0 hr1 hle6 hi0 hi1 hN0le5 h0_2 (filter_subset _ _)
      · have h1_2 : (Y5 ∩ N1).card = 2 := by omega
        exact hcase21 x1 x0 h01.symm hr1 hr0 (fun v h1v h0v => hle6 v h0v h1v) hi1 hi0 hN1le5 h1_2
          (fun z hz => by rcases mem_union.mp (mem_filter.mp hz).1 with h | h; exact mem_union_right _ h; exact mem_union_left _ h)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
