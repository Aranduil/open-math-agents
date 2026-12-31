import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
/-! Reduction P4.H3.R1.H3.R1.H1.R1.H3.R1: |S7| = 2 via 4 hypotheses + absorb_one_block. -/

open private Point Block Space pairs large pairDegree largeDegree quadDegree
  QuadFrame QuadCore QuadCore.subset QuadFrame.linear QuadFrame.maxSize
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V I B S Paint Proper Triples Pairs PairDegree Assign Valid remaining
  rdeg phi used tc pc ac td pd balScore csz cblk
  nb mem_nb nb_card pair2 ends mem_pair_ne
  free_disj_of_rem swap_rdeg_ge mem_tc mem_pc
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

open private IsMatchIn IsMaxMatchIn extend_maximal_matching IsForestOn deg_in_eq_nb_inter absorb_one_block not_self_nb
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1

open scoped BigOperators
open Finset

namespace E19K6H1_H3R1

open E19K6 E19K6H1

private lemma isMatchIn_empty (E : S) (R : B) : IsMatchIn E R ∅ :=
  ⟨empty_subset _, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩

private lemma isMatchIn_insert_edge {E : S} {R : B} {M0 : S} {a b : V}
    (hM : IsMatchIn E R M0) (he : ({a, b} : B) ∈ E) (ha : a ∈ R) (hb : b ∈ R)
    (hdisj : ∀ f ∈ M0, a ∉ f ∧ b ∉ f) :
    IsMatchIn E R (insert ({a, b} : B) M0) := by
  have hd : ∀ f ∈ M0, Disjoint ({a, b} : B) f := fun f hf => disjoint_left.mpr fun z hz hzf => by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (hdisj f hf).1 hzf
    · exact (hdisj f hf).2 hzf
  refine ⟨insert_subset he hM.1, ?_, ?_⟩
  · intro e he'
    rcases mem_insert.mp he' with rfl | hM'
    · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    · exact hM.2.1 e hM'
  · intro e he' f hf' hef
    rcases mem_insert.mp he' with rfl | heM <;> rcases mem_insert.mp hf' with rfl | hfM
    · exact (hef rfl).elim
    · exact hd f hfM
    · exact (hd e heM).symm
    · exact hM.2.2 e heM f hfM hef

private lemma pairDegree_sdiff_one {E F : S} {v : V} {e1 : B}
    (he1E : e1 ∈ E) (he1F : e1 ∈ F) (hv1 : v ∈ e1) :
    PairDegree (E \ F) v + 1 ≤ PairDegree E v := by
  have hsub : insert e1 ((E \ F).filter fun e => v ∈ e) ⊆ E.filter fun e => v ∈ e := fun e he => by
    rcases mem_insert.mp he with rfl | hrest
    · exact mem_filter.mpr ⟨he1E, hv1⟩
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hrest).1).1, (mem_filter.mp hrest).2⟩
  have hnot : e1 ∉ (E \ F).filter fun e => v ∈ e := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 he1F
  have hle := card_le_card hsub
  rw [card_insert_of_notMem hnot] at hle
  change PairDegree (E \ F) v + 1 ≤ PairDegree E v at hle; exact hle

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

private lemma mem_biUnion_id {M0 : S} {v : V} : v ∈ M0.biUnion id ↔ ∃ e ∈ M0, v ∈ e := by
  simp [mem_biUnion]

private lemma card_erase_sub_one {s : B} (a : V) : s.card - 1 ≤ (s.erase a).card := by
  by_cases ha : a ∈ s
  · rw [card_erase_of_mem ha]
  · rw [erase_eq_of_notMem ha]; omega

private lemma two_hall_match {A0 A1 : B}
    (h0 : A0.Nonempty) (h1 : A1.Nonempty) (h01 : 2 ≤ (A0 ∪ A1).card) :
    ∃ t0 t1 : V, t0 ≠ t1 ∧ t0 ∈ A0 ∧ t1 ∈ A1 := by
  obtain ⟨a0, ha0⟩ := h0
  by_cases hex : ∃ a1 ∈ A1, a1 ≠ a0
  · obtain ⟨a1, ha1, hne⟩ := hex; exact ⟨a0, a1, hne.symm, ha0, ha1⟩
  · push Not at hex
    obtain ⟨a1, ha1⟩ := h1
    have ha1_eq : a1 = a0 := hex a1 ha1
    have hne : (A0.erase a0).Nonempty := by
      apply card_pos.mp
      have hsub : A0 ∪ A1 ⊆ insert a0 (A0.erase a0) := fun z hz => by
        rcases mem_union.mp hz with hz0 | hz1
        · by_cases h : z = a0; rw [h]; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_erase.mpr ⟨h, hz0⟩)
        · rw [hex z hz1]; exact mem_insert_self _ _
      have hle := (card_le_card hsub).trans (card_insert_le _ _); omega
    obtain ⟨a0', ha0'⟩ := hne
    exact ⟨a0', a0, (mem_erase.mp ha0').1, (mem_erase.mp ha0').2, ha1_eq ▸ ha1⟩

end E19K6H1_H3R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1

open E19K6 E19K6H1 E19K6H1_H3R1

def H1 : Prop :=
  ∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    (∀ (A' : Assign), Valid c A' → (∀ D, Valid c D → phi M A' ≤ phi M D) → (∀ v : V, rdeg M A' v ≤ 7) →
      ∀ (a b : V), a ≠ b → rdeg M A' a = 7 → rdeg M A' b = 7 →
      (∀ v : V, v ≠ a → v ≠ b → rdeg M A' v ≤ 6) →
      ∀ i0 : I, i0 ∉ used c A' a → i0 ∉ used c A' b → False) →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 : V), x0 ≠ x1 → rdeg M A x0 = 7 → rdeg M A x1 = 7 →
    (∀ v : V, v ≠ x0 → v ≠ x1 → rdeg M A v ≤ 6) → False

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
    ∀ (y : V), ({x0, y} : B) ∈ remaining M A → rdeg M A y ≤ 5

def H3 : Prop :=
  (∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    ∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) ∧
  (∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 : V), x0 ≠ x1 → rdeg M A x0 = 7 → rdeg M A x1 = 7 →
    (∀ v : V, v ≠ x0 → v ≠ x1 → rdeg M A v ≤ 6) →
    ∀ (i0 : I), i0 ∉ used c A x0 → i0 ∉ used c A x1 →
    (∀ y : V, (({x0, y} : B) ∈ remaining M A ∨ ({x1, y} : B) ∈ remaining M A) → rdeg M A y ≤ 5) →
    (univ.filter fun v : V => rdeg M A v = 6).card ≤ 2) ∧
  (∀ (L M : S), QuadFrame L → QuadCore L M →
    ∀ (c : Paint M 6), Proper c →
    ∀ (A : Assign), Valid c A →
    (∀ D, Valid c D → phi M A ≤ phi M D) →
    (∀ v : V, rdeg M A v ≤ 7) →
    (∀ u v : V, rdeg M A u = 7 → rdeg M A v = 7 → ({u, v} : B) ∉ remaining M A) →
    ∀ (x0 x1 : V), x0 ≠ x1 → rdeg M A x0 = 7 → rdeg M A x1 = 7 →
    (∀ v : V, v ≠ x0 → v ≠ x1 → rdeg M A v ≤ 6) →
    ∀ (i0 : I), i0 ∉ used c A x0 → i0 ∉ used c A x1 →
    nb (remaining M A) x1 = nb (remaining M A) x0 →
    (∀ y ∈ nb (remaining M A) x0, rdeg M A y ≤ 5) →
    ∀ (s1 s2 r3 : V), s1 ≠ s2 → s1 ≠ r3 → s2 ≠ r3 →
    s1 ≠ x0 → s1 ≠ x1 → s2 ≠ x0 → s2 ≠ x1 → r3 ≠ x0 → r3 ≠ x1 →
    s1 ∉ nb (remaining M A) x0 → s2 ∉ nb (remaining M A) x0 → r3 ∉ nb (remaining M A) x0 →
    rdeg M A s1 = 6 → rdeg M A s2 = 6 → rdeg M A r3 ≤ 5 →
    ({s1, s2} : B) ∉ remaining M A → ({s1, r3} : B) ∉ remaining M A → ({s2, r3} : B) ∉ remaining M A → False)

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
    (∀ y : V, (({x0, y} : B) ∈ remaining M A ∨ ({x1, y} : B) ∈ remaining M A) → rdeg M A y ≤ 5) →
    (univ.filter fun v : V => rdeg M A v = 6).card ≤ 2 →
    ((nb (remaining M A) x0 ∪ nb (remaining M A) x1).filter fun y => rdeg M A y = 5).card ≤ 2

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
  classical
  intro h1 h2 h3all h4 L M hL hM _ _ c hc _ A hA hmin hle7 hind hS7eq2
  rcases h3all with ⟨hs7_indep, hs6_le2, hno_quad_edge⟩
  have hno_common : ∀ (A' : Assign), Valid c A' → (∀ D, Valid c D → phi M A' ≤ phi M D) → (∀ v : V, rdeg M A' v ≤ 7) →
      ∀ (x0 x1 : V), x0 ≠ x1 → rdeg M A' x0 = 7 → rdeg M A' x1 = 7 →
      (∀ v : V, v ≠ x0 → v ≠ x1 → rdeg M A' v ≤ 6) →
      ∀ i0 : I, i0 ∉ used c A' x0 → i0 ∉ used c A' x1 → False := by
    intro A' hA' hmin' hle7' x0 x1 h01 hr0 hr1 hle6' i0 hi0 hi1
    have hind' := hs7_indep L M hL hM c hc A' hA' hmin' hle7'
    have h2rem : ∀ e ∈ remaining M A', e.card = 2 := fun e he => pair2 (mem_sdiff.mp he).1
    let N0 := nb (remaining M A') x0
    let N1 := nb (remaining M A') x1
    let N := N0 ∪ N1
    let X2 : B := {x0, x1}
    let R01 : B := univ \ (X2 ∪ N)
    let S6 : B := univ.filter fun v : V => rdeg M A' v = 6
    let Y5 : B := N.filter fun y => rdeg M A' y = 5
    have hN0c : N0.card = 7 := by dsimp only [N0]; rw [nb_card (E := remaining M A') h2rem]; exact hr0
    have hN1c : N1.card = 7 := by dsimp only [N1]; rw [nb_card (E := remaining M A') h2rem]; exact hr1
    have hX2c : X2.card = 2 := card_pair h01
    have hdisj_X2_N : Disjoint X2 N := disjoint_left.mpr fun z hzX hzN => by
      simp only [X2, mem_insert, mem_singleton] at hzX
      have hrz : rdeg M A' z = 7 := by rcases hzX with rfl | rfl <;> assumption
      rcases mem_union.mp hzN with h | h
      · exact hind' x0 z hr0 hrz (mem_nb.mp h)
      · exact hind' x1 z hr1 hrz (mem_nb.mp h)
    have hN_ge7 : 7 ≤ N.card := hN0c ▸ card_le_card subset_union_left
    have hR01_add : R01.card + 2 + N.card = 12 := by
      have h1' := card_sdiff_add_card_eq_card (subset_univ (X2 ∪ N))
      rw [card_union_of_disjoint hdisj_X2_N, hX2c, card_univ, Fintype.card_fin] at h1'
      change R01.card + (2 + N.card) = 12 at h1'; omega
    have hR01_le3 : R01.card ≤ 3 := by omega
    have hN_le10 : N.card ≤ 10 := by omega
    have hN_le5 : ∀ y ∈ N, rdeg M A' y ≤ 5 := fun y hy => by
      rcases mem_union.mp hy with h0 | h1'
      · exact h2 L M hL hM c hc A' hA' hmin' hle7' hind' x0 x1 h01 hr0 hr1 hle6' i0 hi0 hi1 y (mem_nb.mp h0)
      · exact h2 L M hL hM c hc A' hA' hmin' hle7' hind' x1 x0 h01.symm hr1 hr0 (fun v h1v h0v => hle6' v h0v h1v) i0 hi1 hi0 y (mem_nb.mp h1')
    have hN_le5' : ∀ y : V, (({x0, y} : B) ∈ remaining M A' ∨ ({x1, y} : B) ∈ remaining M A') → rdeg M A' y ≤ 5 := fun y hy =>
      hN_le5 y (by rcases hy with h | h; exact mem_union_left _ (mem_nb.mpr h); exact mem_union_right _ (mem_nb.mpr h))
    have hS6_le2 : S6.card ≤ 2 := hs6_le2 L M hL hM c hc A' hA' hmin' hle7' hind' x0 x1 h01 hr0 hr1 hle6' i0 hi0 hi1 hN_le5'
    have hS6_sub_R01 : S6 ⊆ R01 := fun s hs => by
      have hrs : rdeg M A' s = 6 := (mem_filter.mp hs).2
      refine mem_sdiff.mpr ⟨mem_univ _, fun hm => ?_⟩
      rcases mem_union.mp hm with hX | hN
      · simp only [X2, mem_insert, mem_singleton] at hX; rcases hX with rfl | rfl <;> omega
      · have := hN_le5 s hN; omega
    have hY5_le2 : Y5.card ≤ 2 := h4 L M hL hM c hc A' hA' hmin' hle7' hind' x0 x1 h01 hr0 hr1 hle6' i0 hi0 hi1 hN_le5' hS6_le2
    have hN_used : ∀ y ∈ N, i0 ∈ used c A' y := fun y hy => by
      rcases mem_union.mp hy with h0 | h1'
      · have hd := free_disj_of_rem hA' hmin' (mem_nb.mp h0)
        by_contra hn; exact disjoint_left.mp hd (mem_sdiff.mpr ⟨mem_univ _, hi0⟩) (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
      · have hd := free_disj_of_rem hA' hmin' (mem_nb.mp h1')
        by_contra hn; exact disjoint_left.mp hd (mem_sdiff.mpr ⟨mem_univ _, hi1⟩) (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
    have hA_i0_to_S6 : ∀ y ∈ N, ∀ p ∈ A', y ∈ p.1 → p.2 = i0 → ∃ s ∈ S6, p.1 = {y, s} := fun y hy p hpA hyp hpi => by
      obtain ⟨z, hyz, hpeq⟩ := ends (pair2 (hA'.1 p hpA).1) hyp
      have hpeq' : (({y, z} : B), i0) ∈ A' := by have : p = ({y, z}, i0) := Prod.ext hpeq hpi; rwa [← this]
      have hrz6 : 6 ≤ rdeg M A' z := by
        rcases mem_union.mp hy with h0 | h1'
        · have := swap_rdeg_ge hA' hmin' (mem_nb.mp h0) hpeq' hi0; omega
        · have := swap_rdeg_ge hA' hmin' (mem_nb.mp h1') hpeq' hi1; omega
      have hz_notX : z ≠ x0 ∧ z ≠ x1 := by
        have hiz : i0 ∈ used c A' z := mem_union_right _ (mem_pc.mpr ⟨_, hpeq', by simp, rfl⟩)
        exact ⟨fun h => hi0 (h ▸ hiz), fun h => hi1 (h ▸ hiz)⟩
      have hrz_eq6 : rdeg M A' z = 6 := le_antisymm (hle6' z hz_notX.1 hz_notX.2) hrz6
      exact ⟨z, mem_filter.mpr ⟨mem_univ _, hrz_eq6⟩, hpeq⟩
    have hblk_disj_X2 : ∀ b ∈ cblk c i0, Disjoint b.1 X2 := fun b hb => disjoint_right.mpr fun x hxX hxb => by
      have hix : i0 ∈ used c A' x := mem_union_left _ (mem_tc.mpr ⟨b, hxb, (mem_filter.mp hb).2⟩)
      simp only [X2, mem_insert, mem_singleton] at hxX; rcases hxX with rfl | rfl <;> exact (by assumption : i0 ∉ used c A' _) hix
    have hcov_bound : ∀ K : B, K ⊆ R01 →
        ∃ Cov : B, Cov ⊆ N ∧ Cov.card ≤ 3 * K.card ∧
        (∀ y ∈ N \ Cov, (∀ p ∈ A', y ∈ p.1 → p.2 = i0 → ¬ (p.1 ∩ K).Nonempty) ∧
          (∀ T ∈ cblk c i0, y ∈ T.1 → Disjoint T.1 K)) := by
      intro K hKsub
      let BK := (cblk c i0).filter fun b => (b.1 ∩ K).Nonempty
      let AK := A'.filter fun p => p.2 = i0 ∧ (p.1 ∩ K).Nonempty
      let Cov := (BK.biUnion fun b => b.1 ∩ N) ∪ (AK.biUnion fun p => p.1 ∩ N)
      have hBK_AK_le : BK.card + AK.card ≤ K.card := by
        have hfb : ∀ b ∈ BK, ∃ k ∈ K, k ∈ b.1 := fun b hb => by
          obtain ⟨k, hk⟩ := (mem_filter.mp hb).2; exact ⟨k, (mem_inter.mp hk).2, (mem_inter.mp hk).1⟩
        have hfa : ∀ p ∈ AK, ∃ k ∈ K, k ∈ p.1 := fun p hp => by
          obtain ⟨k, hk⟩ := (mem_filter.mp hp).2.2; exact ⟨k, (mem_inter.mp hk).2, (mem_inter.mp hk).1⟩
        choose fb hfbK hfbb using hfb
        choose fa hfaK hfap using hfa
        let KB := BK.image fun b => if h : b ∈ BK then fb b h else x0
        let KA := AK.image fun p => if h : p ∈ AK then fa p h else x0
        have hKB_eq : KB.card = BK.card := card_image_of_injOn fun a ha b hb hab => by
          rw [dif_pos (mem_coe.mp ha), dif_pos (mem_coe.mp hb)] at hab
          by_contra hne
          exact hc a b hne ⟨fb a (mem_coe.mp ha), mem_inter.mpr ⟨hfbb a (mem_coe.mp ha), hab ▸ hfbb b (mem_coe.mp hb)⟩⟩
            ((mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2.trans (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2.symm)
        have hKA_eq : KA.card = AK.card := card_image_of_injOn fun p hp q hq hpq => by
          rw [dif_pos (mem_coe.mp hp), dif_pos (mem_coe.mp hq)] at hpq
          by_contra hne
          exact disjoint_left.mp ((hA'.2 p (mem_filter.mp (mem_coe.mp hp)).1 q (mem_filter.mp (mem_coe.mp hq)).1 hne).2
            ((mem_filter.mp (mem_coe.mp hp)).2.1.trans (mem_filter.mp (mem_coe.mp hq)).2.1.symm))
            (hfap p (mem_coe.mp hp)) (hpq ▸ hfap q (mem_coe.mp hq))
        have hdisj_BA : Disjoint KB KA := disjoint_left.mpr fun k hkB hkA => by
          obtain ⟨b, hb, rfl⟩ := mem_image.mp hkB; obtain ⟨p, hp, hpeq⟩ := mem_image.mp hkA
          rw [dif_pos hb] at hpeq; rw [dif_pos hp] at hpeq
          exact disjoint_left.mp ((hA'.1 p (mem_filter.mp hp).1).2 b ((mem_filter.mp (mem_filter.mp hb).1).2.trans (mem_filter.mp hp).2.1.symm))
            (hfbb b hb) (hpeq ▸ hfap p hp)
        have hsub : KB ∪ KA ⊆ K := union_subset
          (fun k hk => by obtain ⟨b, hb, rfl⟩ := mem_image.mp hk; rw [dif_pos hb]; exact hfbK b hb)
          (fun k hk => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hk; rw [dif_pos hp]; exact hfaK p hp)
        have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj_BA, hKB_eq, hKA_eq] at hle; exact hle
      have hCov_sub : Cov ⊆ N := union_subset
        (biUnion_subset.mpr fun _ _ => inter_subset_right)
        (biUnion_subset.mpr fun _ _ => inter_subset_right)
      have hCov_card : Cov.card ≤ 3 * K.card := by
        have h1' := card_union_le (BK.biUnion fun b => b.1 ∩ N) (AK.biUnion fun p => p.1 ∩ N)
        have h2' : (BK.biUnion fun b => b.1 ∩ N).card ≤ 3 * BK.card := by
          refine (card_biUnion_le).trans ((sum_le_sum (g := fun _ => 3) fun b hb => ?_).trans (by rw [sum_const, smul_eq_mul]; omega))
          obtain ⟨k, hk⟩ := (mem_filter.mp hb).2
          have hkN : k ∉ N := fun h => (mem_sdiff.mp (hKsub (mem_inter.mp hk).2)).2 (mem_union_right _ h)
          have hsub : b.1 ∩ N ⊆ b.1.erase k := fun z hz => mem_erase.mpr ⟨fun h => hkN (h ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩
          have h4' := QuadFrame.maxSize hL b.1 (QuadCore.subset hM (mem_filter.mp b.2).1)
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_inter.mp hk).1]; omega)
        have h3' : (AK.biUnion fun p => p.1 ∩ N).card ≤ 3 * AK.card := by
          refine (card_biUnion_le).trans ((sum_le_sum (g := fun _ => 3) fun p hp => ?_).trans (by rw [sum_const, smul_eq_mul]; omega))
          have h2p := pair2 (hA'.1 p (mem_filter.mp hp).1).1
          exact (card_le_card inter_subset_left).trans (by omega)
        change Cov.card ≤ _ at h1'
        omega
      refine ⟨Cov, hCov_sub, hCov_card, fun y hy => ?_⟩
      obtain ⟨hyN, hyNot⟩ := mem_sdiff.mp hy
      refine ⟨fun p hpA hyp hpi hne => hyNot (mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hpA, hpi, hne⟩, mem_inter.mpr ⟨hyp, hyN⟩⟩)),
              fun T hT hyT => disjoint_left.mpr fun k hkT hkK => hyNot (mem_union_left _ (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨hT, ⟨k, mem_inter.mpr ⟨hkT, hkK⟩⟩⟩, mem_inter.mpr ⟨hyT, hyN⟩⟩))⟩
    -- 1. Find T ∈ cblk c i0 with Disjoint T.1 S6, Disjoint T.1 X2, (T.1 ∩ N0).Nonempty, (T.1 ∩ N1).Nonempty, 2 <= (T.1 ∩ N).card!
    have hex_T : ∃ T ∈ cblk c i0, Disjoint T.1 S6 ∧ Disjoint T.1 X2 ∧
        (T.1 ∩ N0).Nonempty ∧ (T.1 ∩ N1).Nonempty ∧ 2 ≤ (T.1 ∩ N).card := by
      by_cases hN9 : 9 ≤ N.card
      · obtain ⟨Cov, _, hCov_le, hCov_ok⟩ := hcov_bound R01 (Subset.refl _)
        have hI_ge4 : 4 ≤ (N0 ∩ N1).card := by
          have := card_union_add_card_inter N0 N1; rw [hN0c, hN1c] at this; change N.card + (N0 ∩ N1).card = 7 + 7 at this; omega
        have hne : ((N0 ∩ N1) \ Cov).Nonempty := by
          apply card_pos.mp
          have h1' := card_sdiff_add_card_inter (N0 ∩ N1) Cov
          have h2' := card_le_card (inter_subset_right (s₁ := N0 ∩ N1) (s₂ := Cov))
          omega
        obtain ⟨ys, hys⟩ := hne
        obtain ⟨hysI, hysNot⟩ := mem_sdiff.mp hys
        have hysN : ys ∈ N := mem_union_left _ (mem_inter.mp hysI).1
        have hysOut : ys ∈ N \ Cov := mem_sdiff.mpr ⟨hysN, hysNot⟩
        have htc : i0 ∈ tc c ys := by
          rcases mem_union.mp (hN_used ys hysN) with h | hpc
          · exact h
          · exfalso; obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hpc
            obtain ⟨s, hsS6, hpeq⟩ := hA_i0_to_S6 ys hysN p hpA hyp hpi
            exact (hCov_ok ys hysOut).1 p hpA hyp hpi ⟨s, mem_inter.mpr ⟨by rw [hpeq]; simp, hS6_sub_R01 hsS6⟩⟩
        obtain ⟨T, hysT, hcT⟩ := mem_tc.mp htc
        have hTblk : T ∈ cblk c i0 := mem_filter.mpr ⟨mem_attach _ _, hcT⟩
        have hTdisjR : Disjoint T.1 R01 := (hCov_ok ys hysOut).2 T hTblk hysT
        have hTdisjX : Disjoint T.1 X2 := hblk_disj_X2 T hTblk
        have hTsubN : T.1 ⊆ N := fun z hz => by
          by_contra hzN
          have hzR : z ∈ R01 := mem_sdiff.mpr ⟨mem_univ _, fun hm => by
            rcases mem_union.mp hm with hX | hN'; exact disjoint_left.mp hTdisjX hz hX; exact hzN hN'⟩
          exact disjoint_left.mp hTdisjR hz hzR
        have hTN : T.1 ∩ N = T.1 := inter_eq_left.mpr hTsubN
        exact ⟨T, hTblk, Disjoint.mono_right hS6_sub_R01 hTdisjR, hTdisjX,
          ⟨ys, mem_inter.mpr ⟨hysT, (mem_inter.mp hysI).1⟩⟩,
          ⟨ys, mem_inter.mpr ⟨hysT, (mem_inter.mp hysI).2⟩⟩,
          by rw [hTN]; have := (mem_filter.mp T.2).2; omega⟩
      · obtain ⟨Cov, _, hCov_le, hCov_ok⟩ := hcov_bound S6 hS6_sub_R01
        have hT_ex : ∃ T ∈ cblk c i0, Disjoint T.1 S6 ∧ Disjoint T.1 X2 ∧ 2 ≤ (T.1 ∩ N).card := by
          by_contra hnoT; push Not at hnoT
          let Bgood := (cblk c i0).filter fun b => Disjoint b.1 S6
          have hle1 : ∀ b ∈ Bgood, (b.1 ∩ N).card ≤ 1 := fun b hb => by
            have h1' := hnoT b (mem_filter.mp hb).1 (mem_filter.mp hb).2 (hblk_disj_X2 b (mem_filter.mp hb).1); omega
          have hR_ge2 : ∀ b ∈ Bgood, 2 ≤ (b.1 ∩ (R01 \ S6)).card := fun b hb => by
            have hbblk := (mem_filter.mp hb).1; have hbS6 := (mem_filter.mp hb).2
            have hsub : b.1 ⊆ (b.1 ∩ N) ∪ (b.1 ∩ (R01 \ S6)) := fun z hz => by
              by_cases hzN : z ∈ N; exact mem_union_left _ (mem_inter.mpr ⟨hz, hzN⟩)
              have hzR : z ∈ R01 := mem_sdiff.mpr ⟨mem_univ _, fun hm => by
                rcases mem_union.mp hm with hX | hN'; exact disjoint_left.mp (hblk_disj_X2 b hbblk) hz hX; exact hzN hN'⟩
              exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzR, fun hs => disjoint_left.mp hbS6 hz hs⟩⟩)
            have hle := (card_le_card hsub).trans (card_union_le _ _)
            have hb3 := (mem_filter.mp b.2).2; have := hle1 b hb; omega
          have hBgood_le1 : Bgood.card ≤ 1 := by
            have hsum : 2 * Bgood.card ≤ (R01 \ S6).card := by
              have hdisj : (Bgood : Set ↑(Triples M)).PairwiseDisjoint (fun b => b.1 ∩ (R01 \ S6)) := fun a ha b hb hab =>
                disjoint_left.mpr fun z hza hzb => hc a b hab ⟨z, mem_inter.mpr ⟨(mem_inter.mp hza).1, (mem_inter.mp hzb).1⟩⟩
                  ((mem_filter.mp (mem_filter.mp ha).1).2.trans (mem_filter.mp (mem_filter.mp hb).1).2.symm)
              have h1' : (Bgood.biUnion fun b => b.1 ∩ (R01 \ S6)).card = ∑ b ∈ Bgood, (b.1 ∩ (R01 \ S6)).card :=
                card_biUnion hdisj
              have h2' : ∑ b ∈ Bgood, 2 ≤ ∑ b ∈ Bgood, (b.1 ∩ (R01 \ S6)).card := sum_le_sum hR_ge2
              rw [sum_const, smul_eq_mul] at h2'
              have h3' : (Bgood.biUnion fun b => b.1 ∩ (R01 \ S6)).card ≤ (R01 \ S6).card :=
                card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
              omega
            have hRS : (R01 \ S6).card + S6.card = R01.card := card_sdiff_add_card_eq_card hS6_sub_R01
            omega
          have hsub_cov : N \ Cov ⊆ Bgood.biUnion fun b => b.1 ∩ N := fun y hy => by
            have hyN := (mem_sdiff.mp hy).1
            have htc : i0 ∈ tc c y := by
              rcases mem_union.mp (hN_used y hyN) with h | hpc
              · exact h
              · exfalso; obtain ⟨p, hpA, hyp, hpi⟩ := mem_pc.mp hpc
                obtain ⟨s, hsS6, hpeq⟩ := hA_i0_to_S6 y hyN p hpA hyp hpi
                exact (hCov_ok y hy).1 p hpA hyp hpi ⟨s, mem_inter.mpr ⟨by rw [hpeq]; simp, hsS6⟩⟩
            obtain ⟨b, hyb, hcb⟩ := mem_tc.mp htc
            have hblk : b ∈ cblk c i0 := mem_filter.mpr ⟨mem_attach _ _, hcb⟩
            exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hblk, (hCov_ok y hy).2 b hblk hyb⟩, mem_inter.mpr ⟨hyb, hyN⟩⟩
          have hle_nc : (N \ Cov).card ≤ Bgood.card := by
            have h1' := (card_le_card hsub_cov).trans card_biUnion_le
            have h2' := (sum_le_sum hle1).trans (by rw [sum_const, smul_eq_mul, mul_one])
            exact h1'.trans h2'
          have hRS : (R01 \ S6).card + S6.card = R01.card := card_sdiff_add_card_eq_card hS6_sub_R01
          have hdiff : (N \ Cov).card + (N ∩ Cov).card = N.card := card_sdiff_add_card_inter N Cov
          have hinter_le : (N ∩ Cov).card ≤ Cov.card := card_le_card inter_subset_right
          by_cases hS2 : S6.card = 2
          · have hBg0 : Bgood.card = 0 := by
              by_contra hpos; obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < Bgood.card)
              have h2' := hR_ge2 b hb
              have h3' := card_le_card (inter_subset_right (s₁ := b.1) (s₂ := R01 \ S6))
              omega
            omega
          · omega
        obtain ⟨T, hTblk, hTS6, hTX2, hTN2⟩ := hT_ex
        have hsub0 : T.1 ∩ N ⊆ (T.1 ∩ N0) ∪ (N \ N0) := fun z hz => by
          by_cases hz0 : z ∈ N0; exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, hz0⟩)
          exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hz).2, hz0⟩)
        have hsub1 : T.1 ∩ N ⊆ (T.1 ∩ N1) ∪ (N \ N1) := fun z hz => by
          by_cases hz1 : z ∈ N1; exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hz).1, hz1⟩)
          exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hz).2, hz1⟩)
        have hd0 : (N \ N0).card + 7 = N.card := by have := card_sdiff_add_card_eq_card (subset_union_left : N0 ⊆ N); rw [hN0c] at this; exact this
        have hd1 : (N \ N1).card + 7 = N.card := by have := card_sdiff_add_card_eq_card (subset_union_right : N1 ⊆ N); rw [hN1c] at this; exact this
        have hc0 : 1 ≤ (T.1 ∩ N0).card := by have := (card_le_card hsub0).trans (card_union_le _ _); omega
        have hc1 : 1 ≤ (T.1 ∩ N1).card := by have := (card_le_card hsub1).trans (card_union_le _ _); omega
        exact ⟨T, hTblk, hTS6, hTX2, card_pos.mp (by omega), card_pos.mp (by omega), hTN2⟩
    obtain ⟨T, hTblk, hTS6, hTX2, hTN0, hTN1, hTN2⟩ := hex_T
    -- No edge of remaining M A' can have both endpoints in T.1 (by QuadFrame.linear)!
    have hno_T_edge : ∀ u ∈ T.1, ∀ v ∈ T.1, ({u, v} : B) ∉ remaining M A' := fun u hu v hv he => by
      have hp : ({u, v} : B) ∈ Pairs M := (mem_sdiff.mp he).1
      have hne : u ≠ v := mem_pair_ne hp
      have h2uv : ({u, v} : B).card = 2 := card_pair hne
      have hT3 : 3 ≤ T.1.card := (mem_filter.mp T.2).2
      have hneq : ({u, v} : B) ≠ T.1 := fun h => by rw [h] at h2uv; omega
      have hsub : ({u, v} : B) ⊆ ({u, v} : B) ∩ T.1 := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mem_inter.mpr ⟨by simp, by assumption⟩
      have hle := QuadFrame.linear hL ({u, v} : B) (QuadCore.subset hM (mem_filter.mp hp).1) T.1 (QuadCore.subset hM (mem_filter.mp T.2).1) hneq
      have := card_le_card hsub; omega
    -- 2. Choose Mi0 = {{x0, t0}, {x1, t1}} covering Y5 ∩ T.1 (all of it if N.card <= 8, else leaving <= 1 with Y5 \ T.1 = ∅)!
    have hTN_un : (T.1 ∩ N0) ∪ (T.1 ∩ N1) = T.1 ∩ N := (inter_union_distrib_left T.1 N0 N1).symm
    have hex_Mi0 : ∃ t0 t1 : V, t0 ≠ t1 ∧ t0 ∈ T.1 ∧ t1 ∈ T.1 ∧ t0 ∈ N0 ∧ t1 ∈ N1 ∧
        ((∀ y ∈ Y5 ∩ T.1, y = t0 ∨ y = t1) ∨
         (∃ y2 ∈ Y5 ∩ T.1, (∀ y ∈ Y5 ∩ T.1, y = t0 ∨ y = t1 ∨ y = y2) ∧ (Y5 \ T.1) = ∅ ∧ 9 ≤ N.card)) := by
      have hYT_le2 : (Y5 ∩ T.1).card ≤ 2 := (card_le_card inter_subset_left).trans hY5_le2
      interval_cases hYTc : (Y5 ∩ T.1).card
      · obtain ⟨t0, t1, hne, ht0, ht1⟩ := two_hall_match hTN0 hTN1 (by rw [hTN_un]; exact hTN2)
        refine ⟨t0, t1, hne, (mem_inter.mp ht0).1, (mem_inter.mp ht1).1, (mem_inter.mp ht0).2, (mem_inter.mp ht1).2, Or.inl fun y hy => ?_⟩
        rw [card_eq_zero.mp hYTc] at hy; exact (notMem_empty _ hy).elim
      · obtain ⟨y1, hy1eq⟩ := card_eq_one.mp hYTc
        have hy1 : y1 ∈ Y5 ∩ T.1 := by rw [hy1eq]; simp
        have hy1T : y1 ∈ T.1 := (mem_inter.mp hy1).2
        have hy1N : y1 ∈ N := (mem_filter.mp (mem_inter.mp hy1).1).1
        have hcov1 : ∀ y ∈ Y5 ∩ T.1, y = y1 := fun y hy => by rw [hy1eq, mem_singleton] at hy; exact hy
        rcases mem_union.mp hy1N with hy1_0 | hy1_1
        · by_cases hex1 : ∃ t1 ∈ T.1 ∩ N1, t1 ≠ y1
          · obtain ⟨t1, ht1, hne⟩ := hex1
            exact ⟨y1, t1, hne.symm, hy1T, (mem_inter.mp ht1).1, hy1_0, (mem_inter.mp ht1).2, Or.inl fun y hy => Or.inl (hcov1 y hy)⟩
          · push Not at hex1
            obtain ⟨a1, ha1⟩ := hTN1
            have hy1_1' : y1 ∈ N1 := (hex1 a1 ha1) ▸ (mem_inter.mp ha1).2
            have hne0 : ((T.1 ∩ N0).erase y1).Nonempty := by
              apply card_pos.mp
              have hsub : T.1 ∩ N ⊆ insert y1 ((T.1 ∩ N0).erase y1) := fun z hz => by
                rw [← hTN_un] at hz; rcases mem_union.mp hz with h0 | h1'
                · by_cases h : z = y1; rw [h]; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_erase.mpr ⟨h, h0⟩)
                · rw [hex1 z h1']; exact mem_insert_self _ _
              have := (card_le_card hsub).trans (card_insert_le _ _); omega
            obtain ⟨t0, ht0⟩ := hne0
            exact ⟨t0, y1, (mem_erase.mp ht0).1, (mem_inter.mp (mem_erase.mp ht0).2).1, hy1T, (mem_inter.mp (mem_erase.mp ht0).2).2, hy1_1', Or.inl fun y hy => Or.inr (hcov1 y hy)⟩
        · by_cases hex0 : ∃ t0 ∈ T.1 ∩ N0, t0 ≠ y1
          · obtain ⟨t0, ht0, hne⟩ := hex0
            exact ⟨t0, y1, hne, (mem_inter.mp ht0).1, hy1T, (mem_inter.mp ht0).2, hy1_1, Or.inl fun y hy => Or.inr (hcov1 y hy)⟩
          · push Not at hex0
            obtain ⟨a0, ha0⟩ := hTN0
            have hy1_0' : y1 ∈ N0 := (hex0 a0 ha0) ▸ (mem_inter.mp ha0).2
            have hne1 : ((T.1 ∩ N1).erase y1).Nonempty := by
              apply card_pos.mp
              have hsub : T.1 ∩ N ⊆ insert y1 ((T.1 ∩ N1).erase y1) := fun z hz => by
                rw [← hTN_un] at hz; rcases mem_union.mp hz with h0 | h1'
                · rw [hex0 z h0]; exact mem_insert_self _ _
                · by_cases h : z = y1; rw [h]; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_erase.mpr ⟨h, h1'⟩)
              have := (card_le_card hsub).trans (card_insert_le _ _); omega
            obtain ⟨t1, ht1⟩ := hne1
            exact ⟨y1, t1, (mem_erase.mp ht1).1.symm, hy1T, (mem_inter.mp (mem_erase.mp ht1).2).1, hy1_0', (mem_inter.mp (mem_erase.mp ht1).2).2, Or.inl fun y hy => Or.inl (hcov1 y hy)⟩
      · obtain ⟨y1, y2, hy12, hy12eq⟩ := card_eq_two.mp hYTc
        have hy1 : y1 ∈ Y5 ∩ T.1 := by rw [hy12eq]; simp
        have hy2 : y2 ∈ Y5 ∩ T.1 := by rw [hy12eq]; simp
        have hy1T : y1 ∈ T.1 := (mem_inter.mp hy1).2; have hy2T : y2 ∈ T.1 := (mem_inter.mp hy2).2
        have hy1N : y1 ∈ N := (mem_filter.mp (mem_inter.mp hy1).1).1
        have hy2N : y2 ∈ N := (mem_filter.mp (mem_inter.mp hy2).1).1
        have hY5_sdiff0 : Y5 \ T.1 = ∅ := card_eq_zero.mp (by have := card_sdiff_add_card_inter Y5 T.1; omega)
        have hcov2 : ∀ y ∈ Y5 ∩ T.1, y = y1 ∨ y = y2 := fun y hy => by rw [hy12eq] at hy; simp only [mem_insert, mem_singleton] at hy; exact hy
        by_cases h10_21 : y1 ∈ N0 ∧ y2 ∈ N1
        · exact ⟨y1, y2, hy12, hy1T, hy2T, h10_21.1, h10_21.2, Or.inl hcov2⟩
        · by_cases h20_11 : y2 ∈ N0 ∧ y1 ∈ N1
          · exact ⟨y2, y1, hy12.symm, hy2T, hy1T, h20_11.1, h20_11.2, Or.inl fun y hy => (hcov2 y hy).symm⟩
          · by_cases hnot0 : y1 ∉ N0 ∧ y2 ∉ N0
            · have hy1_1 : y1 ∈ N1 := by rcases mem_union.mp hy1N with h | h; exact (hnot0.1 h).elim; exact h
              have hy2_1 : y2 ∈ N1 := by rcases mem_union.mp hy2N with h | h; exact (hnot0.2 h).elim; exact h
              have hsub : ({y1, y2} : B) ⊆ N \ N0 := fun z hz => by
                simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
                · exact mem_sdiff.mpr ⟨hy1N, hnot0.1⟩
                · exact mem_sdiff.mpr ⟨hy2N, hnot0.2⟩
              have hN9 : 9 ≤ N.card := by
                have h1' := card_le_card hsub; rw [card_pair hy12] at h1'
                have h2' := card_sdiff_add_card_eq_card (subset_union_left : N0 ⊆ N); rw [hN0c] at h2'; change (N \ N0).card + 7 = N.card at h2'; omega
              obtain ⟨t0, ht0⟩ := hTN0
              have ht0_ne1 : t0 ≠ y1 := fun h => hnot0.1 (h ▸ (mem_inter.mp ht0).2)
              exact ⟨t0, y1, ht0_ne1, (mem_inter.mp ht0).1, hy1T, (mem_inter.mp ht0).2, hy1_1,
                Or.inr ⟨y2, hy2, fun y hy => by rcases hcov2 y hy with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl), hY5_sdiff0, hN9⟩⟩
            · have hnot1 : y1 ∉ N1 ∧ y2 ∉ N1 := by
                by_cases h10 : y1 ∈ N0
                · have h2n1 : y2 ∉ N1 := fun h => h10_21 ⟨h10, h⟩
                  have h20 : y2 ∈ N0 := by rcases mem_union.mp hy2N with h | h; exact h; exact (h2n1 h).elim
                  have h1n1 : y1 ∉ N1 := fun h => h20_11 ⟨h20, h⟩
                  exact ⟨h1n1, h2n1⟩
                · have h20 : y2 ∈ N0 := by by_contra h2n0; exact hnot0 ⟨h10, h2n0⟩
                  have h1n1 : y1 ∉ N1 := fun h => h20_11 ⟨h20, h⟩
                  exact (by rcases mem_union.mp hy1N with h | h; exact h10 h; exact h1n1 h : False).elim
              have hy1_0 : y1 ∈ N0 := by rcases mem_union.mp hy1N with h | h; exact h; exact (hnot1.1 h).elim
              have hy2_0 : y2 ∈ N0 := by rcases mem_union.mp hy2N with h | h; exact h; exact (hnot1.2 h).elim
              have hsub : ({y1, y2} : B) ⊆ N \ N1 := fun z hz => by
                simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
                · exact mem_sdiff.mpr ⟨hy1N, hnot1.1⟩
                · exact mem_sdiff.mpr ⟨hy2N, hnot1.2⟩
              have hN9 : 9 ≤ N.card := by
                have h1' := card_le_card hsub; rw [card_pair hy12] at h1'
                have h2' := card_sdiff_add_card_eq_card (subset_union_right : N1 ⊆ N); rw [hN1c] at h2'; change (N \ N1).card + 7 = N.card at h2'; omega
              obtain ⟨t1, ht1⟩ := hTN1
              have hy1_ne1 : y1 ≠ t1 := fun h => hnot1.1 (h.symm ▸ (mem_inter.mp ht1).2)
              exact ⟨y1, t1, hy1_ne1, hy1T, (mem_inter.mp ht1).1, hy1_0, (mem_inter.mp ht1).2,
                Or.inr ⟨y2, hy2, fun y hy => by rcases hcov2 y hy with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl), hY5_sdiff0, hN9⟩⟩
    obtain ⟨t0, t1, ht01, ht0T, ht1T, ht0N0, ht1N1, hY5_T_cov⟩ := hex_Mi0
    let Mi0 : S := {({x0, t0} : B), ({x1, t1} : B)}
    have hx0nT : x0 ∉ T.1 := fun h => disjoint_left.mp hTX2 h (by simp [X2])
    have hx1nT : x1 ∉ T.1 := fun h => disjoint_left.mp hTX2 h (by simp [X2])
    have ht0_notX : t0 ≠ x0 ∧ t0 ≠ x1 := ⟨fun h => hx0nT (h ▸ ht0T), fun h => hx1nT (h ▸ ht0T)⟩
    have ht1_notX : t1 ≠ x0 ∧ t1 ≠ x1 := ⟨fun h => hx0nT (h ▸ ht1T), fun h => hx1nT (h ▸ ht1T)⟩
    have hMi0 : IsMatchIn (remaining M A') univ Mi0 := by
      have h0 := isMatchIn_insert_edge (isMatchIn_empty (remaining M A') univ) (mem_nb.mp ht1N1) (mem_univ _) (mem_univ _) (fun _ h => (notMem_empty _ h).elim)
      exact isMatchIn_insert_edge h0 (mem_nb.mp ht0N0) (mem_univ _) (mem_univ _) fun f hf => by
        rw [mem_singleton] at hf; subst hf; simp [h01, ht01, ht0_notX.2, ht1_notX.1.symm]
    have hMi0_ok : ∀ e ∈ Mi0, ∀ v ∈ e, v ∈ T.1 ∨ i0 ∉ used c A' v := fun e he v hv => by
      simp only [Mi0, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> simp only [mem_insert, mem_singleton] at hv <;> rcases hv with rfl | rfl
      · exact Or.inr hi0
      · exact Or.inl ht0T
      · exact Or.inr hi1
      · exact Or.inl ht1T
    -- 3. Helper hfinish_M0: given M_base in univ \ T.1 missing x0, x1 and fallback m0 ∈ N0\T, m1 ∈ N1\T outside M_base,
    --    add {x0, m0'}, {x1, m1'} covering ALL of Y5 \ T.1 if N.card <= 8, and leaving <= 1 otherwise!
    have hT_le4 : T.1.card ≤ 4 := QuadFrame.maxSize hL T.1 (QuadCore.subset hM (mem_filter.mp T.2).1)
    have hN0_out_ge3 : 3 ≤ (N0 \ T.1).card := by
      have h1' := card_sdiff_add_card_inter N0 T.1; have h2' := card_le_card (inter_subset_right (s₁ := N0) (s₂ := T.1)); omega
    have hN1_out_ge3 : 3 ≤ (N1 \ T.1).card := by
      have h1' := card_sdiff_add_card_inter N1 T.1; have h2' := card_le_card (inter_subset_right (s₁ := N1) (s₂ := T.1)); omega
    have hS6_out_ge2 : ∀ s ∈ S6, 2 ≤ (nb (remaining M A') s \ T.1).card := fun s hs => by
      have hrs : rdeg M A' s = 6 := (mem_filter.mp hs).2
      have hnc : (nb (remaining M A') s).card = 6 := by rw [nb_card (E := remaining M A') h2rem]; exact hrs
      have h1' := card_sdiff_add_card_inter (nb (remaining M A') s) T.1
      have h2' := card_le_card (inter_subset_right (s₁ := nb (remaining M A') s) (s₂ := T.1)); omega
    have hS6_notT : ∀ s ∈ S6, s ∉ T.1 := fun s hs hsT => disjoint_left.mp hTS6 hsT hs
    have hS6_notX : ∀ s ∈ S6, s ≠ x0 ∧ s ≠ x1 := fun s hs => by
      have hrs := (mem_filter.mp hs).2; exact ⟨fun h => by rw [h] at hrs; omega, fun h => by rw [h] at hrs; omega⟩
    have hS6_notN : ∀ s ∈ S6, s ∉ N := fun s hs hsN => by have := (mem_filter.mp hs).2; have := hN_le5 s hsN; omega
    have hfinish_M0 : ∀ (M_base : S) (m0 m1 : V),
        IsMatchIn (remaining M A') (univ \ T.1) M_base →
        x0 ∉ M_base.biUnion id → x1 ∉ M_base.biUnion id →
        m0 ≠ m1 → m0 ∈ (N0 \ T.1) \ M_base.biUnion id → m1 ∈ (N1 \ T.1) \ M_base.biUnion id →
        ∃ M0 : S, IsMatchIn (remaining M A') (univ \ T.1) M0 ∧ M_base ⊆ M0 ∧
          x0 ∈ M0.biUnion id ∧ x1 ∈ M0.biUnion id ∧
          ((Y5 \ T.1) \ M0.biUnion id).card ≤ 1 ∧
          (N.card ≤ 8 → (Y5 \ T.1) \ M0.biUnion id = ∅) := by
      intro M_base m0 m1 hMb hx0nB hx1nB hm01 hm0B hm1B
      let Need : B := (Y5 \ T.1) \ M_base.biUnion id
      have hNeed_le2 : Need.card ≤ 2 := (card_le_card (sdiff_subset.trans sdiff_subset)).trans hY5_le2
      have hchoose : ∃ a0 a1 : V, a0 ≠ a1 ∧ a0 ∈ (N0 \ T.1) \ M_base.biUnion id ∧ a1 ∈ (N1 \ T.1) \ M_base.biUnion id ∧
          (Need \ {a0, a1}).card ≤ 1 ∧ (N.card ≤ 8 → Need ⊆ {a0, a1}) := by
        interval_cases hNc : Need.card
        · have hNe : Need = ∅ := card_eq_zero.mp hNc
          exact ⟨m0, m1, hm01, hm0B, hm1B, by rw [hNe]; simp, fun _ => by rw [hNe]; exact empty_subset _⟩
        · obtain ⟨y, hyeq⟩ := card_eq_one.mp hNc
          have hy : y ∈ Need := by rw [hyeq]; simp
          have hyN : y ∈ N := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hy).1).1).1
          have hynT : y ∉ T.1 := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
          have hynB : y ∉ M_base.biUnion id := (mem_sdiff.mp hy).2
          by_cases hym : y = m0 ∨ y = m1
          · have hsub : Need ⊆ {m0, m1} := by rw [hyeq]; intro z hz; rw [mem_singleton] at hz; subst hz; rcases hym with rfl | rfl <;> simp
            exact ⟨m0, m1, hm01, hm0B, hm1B, by rw [sdiff_eq_empty_iff_subset.mpr hsub]; simp, fun _ => hsub⟩
          · push Not at hym
            rcases mem_union.mp hyN with hy0 | hy1
            · have hsub : Need ⊆ {y, m1} := by rw [hyeq]; intro z hz; rw [mem_singleton] at hz; simp [hz]
              exact ⟨y, m1, hym.2, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy0, hynT⟩, hynB⟩, hm1B,
                by rw [sdiff_eq_empty_iff_subset.mpr hsub]; simp, fun _ => hsub⟩
            · have hsub : Need ⊆ {m0, y} := by rw [hyeq]; intro z hz; rw [mem_singleton] at hz; simp [hz]
              exact ⟨m0, y, fun h => hym.1 h.symm, hm0B, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy1, hynT⟩, hynB⟩,
                by rw [sdiff_eq_empty_iff_subset.mpr hsub]; simp, fun _ => hsub⟩
        · obtain ⟨y1, y2, hy12, hy12eq⟩ := card_eq_two.mp hNc
          have hy1 : y1 ∈ Need := by rw [hy12eq]; simp
          have hy2 : y2 ∈ Need := by rw [hy12eq]; simp
          have hy1N : y1 ∈ N := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hy1).1).1).1
          have hy2N : y2 ∈ N := (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hy2).1).1).1
          have hy1nT : y1 ∉ T.1 := (mem_sdiff.mp (mem_sdiff.mp hy1).1).2
          have hy2nT : y2 ∉ T.1 := (mem_sdiff.mp (mem_sdiff.mp hy2).1).2
          have hy1nB : y1 ∉ M_base.biUnion id := (mem_sdiff.mp hy1).2
          have hy2nB : y2 ∉ M_base.biUnion id := (mem_sdiff.mp hy2).2
          by_cases h10_21 : y1 ∈ N0 ∧ y2 ∈ N1
          · have hsub : Need ⊆ {y1, y2} := by rw [hy12eq]
            exact ⟨y1, y2, hy12, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h10_21.1, hy1nT⟩, hy1nB⟩,
              mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h10_21.2, hy2nT⟩, hy2nB⟩,
              by rw [sdiff_eq_empty_iff_subset.mpr hsub]; simp, fun _ => hsub⟩
          · by_cases h20_11 : y2 ∈ N0 ∧ y1 ∈ N1
            · have hsub : Need ⊆ {y2, y1} := by rw [hy12eq]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl
              exact ⟨y2, y1, hy12.symm, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h20_11.1, hy2nT⟩, hy2nB⟩,
                mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h20_11.2, hy1nT⟩, hy1nB⟩,
                by rw [sdiff_eq_empty_iff_subset.mpr hsub]; simp, fun _ => hsub⟩
            · have hN9 : 9 ≤ N.card := by
                by_cases h10 : y1 ∈ N0
                · have h2n1 : y2 ∉ N1 := fun h => h10_21 ⟨h10, h⟩
                  have h20 : y2 ∈ N0 := by rcases mem_union.mp hy2N with h | h; exact h; exact (h2n1 h).elim
                  have h1n1 : y1 ∉ N1 := fun h => h20_11 ⟨h20, h⟩
                  have hsub : ({y1, y2} : B) ⊆ N \ N1 := fun z hz => by
                    simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
                    · exact mem_sdiff.mpr ⟨hy1N, h1n1⟩
                    · exact mem_sdiff.mpr ⟨hy2N, h2n1⟩
                  have h1' := card_le_card hsub; rw [card_pair hy12] at h1'
                  have h2' := card_sdiff_add_card_eq_card (subset_union_right : N1 ⊆ N); rw [hN1c] at h2'; change (N \ N1).card + 7 = N.card at h2'; omega
                · have h11 : y1 ∈ N1 := by rcases mem_union.mp hy1N with h | h; exact (h10 h).elim; exact h
                  have h2n0 : y2 ∉ N0 := fun h => h20_11 ⟨h, h11⟩
                  have hsub : ({y1, y2} : B) ⊆ N \ N0 := fun z hz => by
                    simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
                    · exact mem_sdiff.mpr ⟨hy1N, h10⟩
                    · exact mem_sdiff.mpr ⟨hy2N, h2n0⟩
                  have h1' := card_le_card hsub; rw [card_pair hy12] at h1'
                  have h2' := card_sdiff_add_card_eq_card (subset_union_left : N0 ⊆ N); rw [hN0c] at h2'; change (N \ N0).card + 7 = N.card at h2'; omega
              have hle1_of : ∀ a0 a1 : V, y1 ∈ ({a0, a1} : B) → (Need \ {a0, a1}).card ≤ 1 := fun a0 a1 hy1in => by
                have hsub : Need \ {a0, a1} ⊆ {y2} := fun z hz => by
                  have hzN := (mem_sdiff.mp hz).1; have hzn := (mem_sdiff.mp hz).2
                  rw [hy12eq] at hzN; simp only [mem_insert, mem_singleton] at hzN
                  rcases hzN with rfl | rfl; exact (hzn hy1in).elim; simp
                exact (card_le_card hsub).trans (by simp)
              by_cases hym : y1 = m0 ∨ y1 = m1
              · exact ⟨m0, m1, hm01, hm0B, hm1B, hle1_of m0 m1 (by rcases hym with rfl | rfl <;> simp), fun h => by omega⟩
              · push Not at hym
                rcases mem_union.mp hy1N with hy1_0 | hy1_1
                · exact ⟨y1, m1, hym.2, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy1_0, hy1nT⟩, hy1nB⟩, hm1B, hle1_of y1 m1 (by simp), fun h => by omega⟩
                · exact ⟨m0, y1, fun h => hym.1 h.symm, hm0B, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy1_1, hy1nT⟩, hy1nB⟩, hle1_of m0 y1 (by simp), fun h => by omega⟩
      obtain ⟨a0, a1, ha01, ha0B, ha1B, hle1, hle8⟩ := hchoose
      have ha0N0 := (mem_sdiff.mp (mem_sdiff.mp ha0B).1).1; have ha0nT := (mem_sdiff.mp (mem_sdiff.mp ha0B).1).2
      have ha0nB := (mem_sdiff.mp ha0B).2
      have ha1N1 := (mem_sdiff.mp (mem_sdiff.mp ha1B).1).1; have ha1nT := (mem_sdiff.mp (mem_sdiff.mp ha1B).1).2
      have ha1nB := (mem_sdiff.mp ha1B).2
      have ha0X : a0 ≠ x0 ∧ a0 ≠ x1 := ⟨fun h => disjoint_left.mp hdisj_X2_N (by simp [X2]) (h ▸ mem_union_left _ ha0N0),
                                        fun h => disjoint_left.mp hdisj_X2_N (by simp [X2]) (h ▸ mem_union_left _ ha0N0)⟩
      have ha1X : a1 ≠ x0 ∧ a1 ≠ x1 := ⟨fun h => disjoint_left.mp hdisj_X2_N (by simp [X2]) (h ▸ mem_union_right _ ha1N1),
                                        fun h => disjoint_left.mp hdisj_X2_N (by simp [X2]) (h ▸ mem_union_right _ ha1N1)⟩
      let M1 := insert ({x1, a1} : B) M_base
      have hM1 : IsMatchIn (remaining M A') (univ \ T.1) M1 :=
        isMatchIn_insert_edge hMb (mem_nb.mp ha1N1) (mem_sdiff.mpr ⟨mem_univ _, hx1nT⟩) (mem_sdiff.mpr ⟨mem_univ _, ha1nT⟩)
          fun f hf => ⟨fun h => hx1nB (mem_biUnion_id.mpr ⟨f, hf, h⟩), fun h => ha1nB (mem_biUnion_id.mpr ⟨f, hf, h⟩)⟩
      let M0 := insert ({x0, a0} : B) M1
      have hM0 : IsMatchIn (remaining M A') (univ \ T.1) M0 :=
        isMatchIn_insert_edge hM1 (mem_nb.mp ha0N0) (mem_sdiff.mpr ⟨mem_univ _, hx0nT⟩) (mem_sdiff.mpr ⟨mem_univ _, ha0nT⟩)
          fun f hf => by
            rcases mem_insert.mp hf with rfl | hfB
            · simp [h01, ha1X.1.symm, ha0X.2, ha01]
            · exact ⟨fun h => hx0nB (mem_biUnion_id.mpr ⟨f, hfB, h⟩), fun h => ha0nB (mem_biUnion_id.mpr ⟨f, hfB, h⟩)⟩
      have hMb_sub : M_base ⊆ M0 := (subset_insert _ _).trans (subset_insert _ _)
      have hY_sub : (Y5 \ T.1) \ M0.biUnion id ⊆ Need \ {a0, a1} := fun z hz => by
        obtain ⟨hzYT, hznM0⟩ := mem_sdiff.mp hz
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzYT, fun hzB => hznM0 (biUnion_subset_biUnion_of_subset_left id hMb_sub hzB)⟩, fun hza => ?_⟩
        simp only [mem_insert, mem_singleton] at hza
        rcases hza with rfl | rfl
        · exact hznM0 (mem_biUnion_id.mpr ⟨_, mem_insert_self _ _, by simp⟩)
        · exact hznM0 (mem_biUnion_id.mpr ⟨_, mem_insert_of_mem (mem_insert_self _ _), by simp⟩)
      refine ⟨M0, hM0, hMb_sub,
        mem_biUnion_id.mpr ⟨_, mem_insert_self _ _, by simp⟩,
        mem_biUnion_id.mpr ⟨_, mem_insert_of_mem (mem_insert_self _ _), by simp⟩,
        (card_le_card hY_sub).trans hle1,
        fun h8 => eq_empty_iff_forall_notMem.mpr fun z hz => by
          have hz' := hY_sub hz; exact (mem_sdiff.mp hz').2 (hle8 h8 (mem_sdiff.mp hz').1)⟩
    -- 4. Build M0 for S6.card = 0, 1, 2!
    have hex_M0 : ∃ M0 : S, IsMatchIn (remaining M A') (univ \ T.1) M0 ∧
        (x0 ∈ M0.biUnion id ∧ x1 ∈ M0.biUnion id ∧ ∀ s ∈ S6, s ∈ M0.biUnion id) ∧
        (∀ s1 ∈ S6, ∀ s2 ∈ S6, s1 ≠ s2 → ({s1, s2} : B) ∈ remaining M A' → ({s1, s2} : B) ∈ M0) ∧
        (S6.card = 1 → (R01 \ (S6 ∪ T.1)).card = 1 → ∀ s ∈ S6, ∀ r ∈ (R01 \ (S6 ∪ T.1)) \ M0.biUnion id, ({s, r} : B) ∉ remaining M A') ∧
        ((Y5 \ T.1) \ M0.biUnion id).card ≤ 1 ∧
        (N.card ≤ 8 → (Y5 \ T.1) \ M0.biUnion id = ∅) := by
      interval_cases hS6c : S6.card
      · have hS6e : S6 = ∅ := card_eq_zero.mp hS6c
        obtain ⟨m0, hm0⟩ := card_pos.mp (by omega : 0 < (N0 \ T.1).card)
        obtain ⟨m1, hm1⟩ := card_pos.mp (by have := card_erase_sub_one (s := N1 \ T.1) m0; omega : 0 < ((N1 \ T.1).erase m0).card)
        obtain ⟨M0, hM0, _, hx0M0, hx1M0, hY1, hY8⟩ := hfinish_M0 ∅ m0 m1 (isMatchIn_empty _ _)
          (by simp) (by simp) (mem_erase.mp hm1).1.symm
          (mem_sdiff.mpr ⟨hm0, by simp⟩) (mem_sdiff.mpr ⟨(mem_erase.mp hm1).2, by simp⟩)
        exact ⟨M0, hM0, ⟨hx0M0, hx1M0, fun s hs => by rw [hS6e] at hs; exact (notMem_empty _ hs).elim⟩,
          fun s hs => by rw [hS6e] at hs; exact (notMem_empty _ hs).elim,
          fun h => by omega, hY1, hY8⟩
      · obtain ⟨s1, hs1eq⟩ := card_eq_one.mp hS6c
        have hs1 : s1 ∈ S6 := by rw [hs1eq]; simp
        have hpick_ms : ∃ ms ∈ nb (remaining M A') s1 \ T.1,
            ms ∈ R01 \ (S6 ∪ T.1) ∨ ∀ r ∈ R01 \ (S6 ∪ T.1), ({s1, r} : B) ∉ remaining M A' := by
          by_cases hex : ∃ r ∈ R01 \ (S6 ∪ T.1), ({s1, r} : B) ∈ remaining M A'
          · obtain ⟨r, hr, hsr⟩ := hex
            exact ⟨r, mem_sdiff.mpr ⟨mem_nb.mpr hsr, fun h => (mem_sdiff.mp hr).2 (mem_union_right _ h)⟩, Or.inl hr⟩
          · push Not at hex
            obtain ⟨ms, hms⟩ := card_pos.mp (by have := hS6_out_ge2 s1 hs1; omega : 0 < (nb (remaining M A') s1 \ T.1).card)
            exact ⟨ms, hms, Or.inr hex⟩
        obtain ⟨ms, hms, hms_opt⟩ := hpick_ms
        have hms_nb := (mem_sdiff.mp hms).1; have hms_nT := (mem_sdiff.mp hms).2
        have hms_neX : ms ≠ x0 ∧ ms ≠ x1 := ⟨fun h => (hS6_notN s1 hs1) (mem_union_left _ (mem_nb.mpr (by rw [Finset.pair_comm]; exact h ▸ mem_nb.mp hms_nb))),
                                             fun h => (hS6_notN s1 hs1) (mem_union_right _ (mem_nb.mpr (by rw [Finset.pair_comm]; exact h ▸ mem_nb.mp hms_nb)))⟩
        let M_base : S := {({s1, ms} : B)}
        have hMb : IsMatchIn (remaining M A') (univ \ T.1) M_base :=
          isMatchIn_insert_edge (isMatchIn_empty _ _) (mem_nb.mp hms_nb)
            (mem_sdiff.mpr ⟨mem_univ _, hS6_notT s1 hs1⟩) (mem_sdiff.mpr ⟨mem_univ _, hms_nT⟩) (fun _ h => (notMem_empty _ h).elim)
        have hMb_bi : M_base.biUnion id = {s1, ms} := by simp [M_base]
        obtain ⟨m0, hm0⟩ := card_pos.mp (by have := card_erase_sub_one (s := N0 \ T.1) ms; omega : 0 < ((N0 \ T.1).erase ms).card)
        have hm0_nes := (mem_erase.mp hm0).1; have hm0_mem := (mem_erase.mp hm0).2
        obtain ⟨m1, hm1⟩ := card_pos.mp (by
          have ha := card_erase_sub_one (s := N1 \ T.1) ms
          have hb := card_erase_sub_one (s := (N1 \ T.1).erase ms) m0; omega : 0 < (((N1 \ T.1).erase ms).erase m0).card)
        have hm1_ne0 := (mem_erase.mp hm1).1; have hm1_nes := (mem_erase.mp (mem_erase.mp hm1).2).1
        have hm1_mem := (mem_erase.mp (mem_erase.mp hm1).2).2
        have hm0_notB : m0 ∉ M_base.biUnion id := by
          rw [hMb_bi]; simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => hS6_notN s1 hs1 (h ▸ mem_union_left _ (mem_sdiff.mp hm0_mem).1), hm0_nes⟩
        have hm1_notB : m1 ∉ M_base.biUnion id := by
          rw [hMb_bi]; simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => hS6_notN s1 hs1 (h ▸ mem_union_right _ (mem_sdiff.mp hm1_mem).1), hm1_nes⟩
        have hx0_notB : x0 ∉ M_base.biUnion id := by rw [hMb_bi]; simp [(hS6_notX s1 hs1).1.symm, hms_neX.1.symm]
        have hx1_notB : x1 ∉ M_base.biUnion id := by rw [hMb_bi]; simp [(hS6_notX s1 hs1).2.symm, hms_neX.2.symm]
        obtain ⟨M0, hM0, hMb_sub, hx0M0, hx1M0, hY1, hY8⟩ := hfinish_M0 M_base m0 m1 hMb hx0_notB hx1_notB
          hm1_ne0.symm (mem_sdiff.mpr ⟨hm0_mem, hm0_notB⟩) (mem_sdiff.mpr ⟨hm1_mem, hm1_notB⟩)
        have hs1M0 : s1 ∈ M0.biUnion id := biUnion_subset_biUnion_of_subset_left id hMb_sub (by rw [hMb_bi]; simp)
        have hmsM0 : ms ∈ M0.biUnion id := biUnion_subset_biUnion_of_subset_left id hMb_sub (by rw [hMb_bi]; simp)
        refine ⟨M0, hM0, ⟨hx0M0, hx1M0, fun s hs => by rw [hs1eq, mem_singleton] at hs; exact hs ▸ hs1M0⟩,
          fun sa hsa sb hsb hne => by rw [hs1eq, mem_singleton] at hsa hsb; exact (hne (hsa.trans hsb.symm)).elim,
          fun _ hcard1 s hs r hr => ?_, hY1, hY8⟩
        rw [hs1eq, mem_singleton] at hs; subst hs
        rcases hms_opt with hmsR | hno_r
        · exfalso
          obtain ⟨u, hueq⟩ := card_eq_one.mp hcard1
          have h1' : r = u := by have := (mem_sdiff.mp hr).1; rw [hueq, mem_singleton] at this; exact this
          have h2' : ms = u := by rw [hueq, mem_singleton] at hmsR; exact hmsR
          exact (mem_sdiff.mp hr).2 ((h1'.trans h2'.symm) ▸ hmsM0)
        · exact hno_r r (mem_sdiff.mp hr).1
      · -- S6.card = 2: S6 = {s1, s2}!
        obtain ⟨s1, s2, hs12, hS6eq⟩ := card_eq_two.mp hS6c
        have hs1 : s1 ∈ S6 := by rw [hS6eq]; simp
        have hs2 : s2 ∈ S6 := by rw [hS6eq]; simp
        by_cases he12 : ({s1, s2} : B) ∈ remaining M A'
        · let M_base : S := {({s1, s2} : B)}
          have hMb : IsMatchIn (remaining M A') (univ \ T.1) M_base :=
            isMatchIn_insert_edge (isMatchIn_empty _ _) he12
              (mem_sdiff.mpr ⟨mem_univ _, hS6_notT s1 hs1⟩) (mem_sdiff.mpr ⟨mem_univ _, hS6_notT s2 hs2⟩) (fun _ h => (notMem_empty _ h).elim)
          have hMb_bi : M_base.biUnion id = {s1, s2} := by simp [M_base]
          obtain ⟨m0, hm0⟩ := card_pos.mp (by omega : 0 < (N0 \ T.1).card)
          obtain ⟨m1, hm1⟩ := card_pos.mp (by have := card_erase_sub_one (s := N1 \ T.1) m0; omega : 0 < ((N1 \ T.1).erase m0).card)
          have hm1_ne0 := (mem_erase.mp hm1).1; have hm1_mem := (mem_erase.mp hm1).2
          have hm0_notB : m0 ∉ M_base.biUnion id := by
            rw [hMb_bi]; simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => hS6_notN s1 hs1 (h ▸ mem_union_left _ (mem_sdiff.mp hm0).1),
                   fun h => hS6_notN s2 hs2 (h ▸ mem_union_left _ (mem_sdiff.mp hm0).1)⟩
          have hm1_notB : m1 ∉ M_base.biUnion id := by
            rw [hMb_bi]; simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => hS6_notN s1 hs1 (h ▸ mem_union_right _ (mem_sdiff.mp hm1_mem).1),
                   fun h => hS6_notN s2 hs2 (h ▸ mem_union_right _ (mem_sdiff.mp hm1_mem).1)⟩
          have hx0_notB : x0 ∉ M_base.biUnion id := by rw [hMb_bi]; simp [(hS6_notX s1 hs1).1.symm, (hS6_notX s2 hs2).1.symm]
          have hx1_notB : x1 ∉ M_base.biUnion id := by rw [hMb_bi]; simp [(hS6_notX s1 hs1).2.symm, (hS6_notX s2 hs2).2.symm]
          obtain ⟨M0, hM0, hMb_sub, hx0M0, hx1M0, hY1, hY8⟩ := hfinish_M0 M_base m0 m1 hMb hx0_notB hx1_notB
            hm1_ne0.symm (mem_sdiff.mpr ⟨hm0, hm0_notB⟩) (mem_sdiff.mpr ⟨hm1_mem, hm1_notB⟩)
          have h12M0 : ({s1, s2} : B) ∈ M0 := hMb_sub (by simp [M_base])
          refine ⟨M0, hM0, ⟨hx0M0, hx1M0, fun s hs => by
            rw [hS6eq] at hs; simp only [mem_insert, mem_singleton] at hs
            rcases hs with rfl | rfl <;> exact mem_biUnion_id.mpr ⟨_, h12M0, by simp⟩⟩,
            fun sa hsa sb hsb hne _ => by
              rw [hS6eq] at hsa hsb; simp only [mem_insert, mem_singleton] at hsa hsb
              rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
              · exact (hne rfl).elim
              · exact h12M0
              · rw [Finset.pair_comm]; exact h12M0
              · exact (hne rfl).elim,
            fun h => by omega, hY1, hY8⟩
        · have hno12 : ∀ sa ∈ S6, ∀ sb ∈ S6, sa ≠ sb → ({sa, sb} : B) ∉ remaining M A' := fun sa hsa sb hsb hne => by
            rw [hS6eq] at hsa hsb; simp only [mem_insert, mem_singleton] at hsa hsb
            rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
            · exact (hne rfl).elim
            · exact he12
            · rw [Finset.pair_comm]; exact he12
            · exact (hne rfl).elim
          by_cases hex_sr : ∃ s ∈ S6, ∃ r ∈ R01 \ (S6 ∪ T.1), ({s, r} : B) ∈ remaining M A'
          · obtain ⟨sa, hsa, r3, hr3, hsar3⟩ := hex_sr
            have hsb_ex : ∃ sb ∈ S6, sb ≠ sa := by
              rw [hS6eq] at hsa; simp only [mem_insert, mem_singleton] at hsa
              rcases hsa with rfl | rfl; exact ⟨s2, hs2, hs12.symm⟩; exact ⟨s1, hs1, hs12⟩
            obtain ⟨sb, hsb, hsba⟩ := hsb_ex
            have hS6_ab : S6 = {sa, sb} := (eq_of_subset_of_card_le (fun z hz => by
              simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption) (by rw [card_pair hsba.symm, hS6c])).symm
            have hr3R : r3 ∈ R01 := (mem_sdiff.mp hr3).1
            have hr3nS : r3 ∉ S6 := fun h => (mem_sdiff.mp hr3).2 (mem_union_left _ h)
            have hr3nT : r3 ∉ T.1 := fun h => (mem_sdiff.mp hr3).2 (mem_union_right _ h)
            have hr3_uniq : ∀ r ∈ R01 \ (S6 ∪ T.1), r = r3 := fun r hr => by
              have hcard_le1 : (R01 \ (S6 ∪ T.1)).card ≤ 1 := by
                have hsub : R01 \ (S6 ∪ T.1) ⊆ R01 \ S6 := sdiff_subset_sdiff (Subset.refl _) subset_union_left
                have := card_le_card hsub; have := card_sdiff_add_card_eq_card hS6_sub_R01; omega
              have h1' : (R01 \ (S6 ∪ T.1)).card = 1 := le_antisymm hcard_le1 (card_pos.mpr ⟨r3, hr3⟩)
              obtain ⟨u, hu⟩ := card_eq_one.mp h1'
              have ha' : r = u := by rw [hu, mem_singleton] at hr; exact hr
              have hb' : r3 = u := by rw [hu, mem_singleton] at hr3; exact hr3
              exact ha'.trans hb'.symm
            have hsb_N : ((nb (remaining M A') sb \ T.1) \ {r3}).Nonempty := by
              apply card_pos.mp
              have h2' := hS6_out_ge2 sb hsb
              have h1' := card_sdiff_add_card_inter (nb (remaining M A') sb \ T.1) {r3}
              have h3' := card_le_card (inter_subset_right (s₁ := nb (remaining M A') sb \ T.1) (s₂ := {r3})); simp at h3'; omega
            obtain ⟨msb, hmsb⟩ := hsb_N
            have hmsb_nb := (mem_sdiff.mp (mem_sdiff.mp hmsb).1).1
            have hmsb_nT := (mem_sdiff.mp (mem_sdiff.mp hmsb).1).2
            have hmsb_ner3 : msb ≠ r3 := by simpa using (mem_sdiff.mp hmsb).2
            have hmsbN : msb ∈ N := by
              by_contra hn
              have hnotX : msb ∉ X2 := fun hm => by
                simp only [X2, mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl
                · exact hS6_notN sb hsb (mem_union_left _ (mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hmsb_nb)))
                · exact hS6_notN sb hsb (mem_union_right _ (mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hmsb_nb)))
              have hR : msb ∈ R01 := mem_sdiff.mpr ⟨mem_univ _, fun hm => by rcases mem_union.mp hm with h | h; exact hnotX h; exact hn h⟩
              by_cases hS : msb ∈ S6
              · exact hno12 sb hsb msb hS (fun h => not_self_nb h2rem sb (h ▸ hmsb_nb)) (mem_nb.mp hmsb_nb)
              · exact hmsb_ner3 (hr3_uniq msb (mem_sdiff.mpr ⟨hR, fun hm => by rcases mem_union.mp hm with h | h; exact hS h; exact hmsb_nT h⟩))
            have hr3_notN : r3 ∉ N := fun h => (mem_sdiff.mp hr3R).2 (mem_union_right _ h)
            have hr3_notX : r3 ≠ x0 ∧ r3 ≠ x1 := ⟨fun h => (mem_sdiff.mp hr3R).2 (mem_union_left _ (by simp [X2, h])),
                                                   fun h => (mem_sdiff.mp hr3R).2 (mem_union_left _ (by simp [X2, h]))⟩
            have hmsb_notX : msb ≠ x0 ∧ msb ≠ x1 := ⟨fun h => disjoint_left.mp hdisj_X2_N (by simp [X2]) (h ▸ hmsbN),
                                                     fun h => disjoint_left.mp hdisj_X2_N (by simp [X2]) (h ▸ hmsbN)⟩
            have hmsb_notS : msb ≠ sa ∧ msb ≠ sb := ⟨fun h => hS6_notN sa hsa (h ▸ hmsbN), fun h => hS6_notN sb hsb (h ▸ hmsbN)⟩
            let M_base : S := {({sb, msb} : B), ({sa, r3} : B)}
            have hMb : IsMatchIn (remaining M A') (univ \ T.1) M_base := by
              have h1' := isMatchIn_insert_edge (isMatchIn_empty _ _) hsar3
                (mem_sdiff.mpr ⟨mem_univ _, hS6_notT sa hsa⟩) (mem_sdiff.mpr ⟨mem_univ _, hr3nT⟩) (fun _ h => (notMem_empty _ h).elim)
              exact isMatchIn_insert_edge h1' (mem_nb.mp hmsb_nb)
                (mem_sdiff.mpr ⟨mem_univ _, hS6_notT sb hsb⟩) (mem_sdiff.mpr ⟨mem_univ _, hmsb_nT⟩) fun f hf => by
                  have hsb_ner3 : sb ≠ r3 := fun h => hr3nS (h ▸ hsb)
                  rw [mem_singleton] at hf; subst hf; simp [hsba, hsb_ner3, hmsb_notS.1, hmsb_ner3]
            have hMb_bi : M_base.biUnion id = {sb, msb, sa, r3} := by
              ext z; simp only [M_base, mem_biUnion, id_eq, mem_insert, mem_singleton]
              exact ⟨fun ⟨_, h, hz⟩ => by rcases h with rfl | rfl <;> simp only [mem_insert, mem_singleton] at hz <;> rcases hz with rfl | rfl <;> simp,
                     fun h => by rcases h with rfl | rfl | rfl | rfl; exact ⟨_, Or.inl rfl, by simp⟩; exact ⟨_, Or.inl rfl, by simp⟩; exact ⟨_, Or.inr rfl, by simp⟩; exact ⟨_, Or.inr rfl, by simp⟩⟩
            obtain ⟨m0, hm0⟩ := card_pos.mp (by have := card_erase_sub_one (s := N0 \ T.1) msb; omega : 0 < ((N0 \ T.1).erase msb).card)
            have hm0_neb := (mem_erase.mp hm0).1; have hm0_mem := (mem_erase.mp hm0).2
            obtain ⟨m1, hm1⟩ := card_pos.mp (by
              have ha := card_erase_sub_one (s := N1 \ T.1) msb
              have hb := card_erase_sub_one (s := (N1 \ T.1).erase msb) m0; omega : 0 < (((N1 \ T.1).erase msb).erase m0).card)
            have hm1_ne0 := (mem_erase.mp hm1).1; have hm1_neb := (mem_erase.mp (mem_erase.mp hm1).2).1
            have hm1_mem := (mem_erase.mp (mem_erase.mp hm1).2).2
            have hm0_notB : m0 ∉ M_base.biUnion id := by
              rw [hMb_bi]; simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => hS6_notN sb hsb (h ▸ mem_union_left _ (mem_sdiff.mp hm0_mem).1), hm0_neb,
                     fun h => hS6_notN sa hsa (h ▸ mem_union_left _ (mem_sdiff.mp hm0_mem).1),
                     fun h => hr3_notN (h ▸ mem_union_left _ (mem_sdiff.mp hm0_mem).1)⟩
            have hm1_notB : m1 ∉ M_base.biUnion id := by
              rw [hMb_bi]; simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => hS6_notN sb hsb (h ▸ mem_union_right _ (mem_sdiff.mp hm1_mem).1), hm1_neb,
                     fun h => hS6_notN sa hsa (h ▸ mem_union_right _ (mem_sdiff.mp hm1_mem).1),
                     fun h => hr3_notN (h ▸ mem_union_right _ (mem_sdiff.mp hm1_mem).1)⟩
            have hx0_notB : x0 ∉ M_base.biUnion id := by
              rw [hMb_bi]; simp [(hS6_notX sb hsb).1.symm, hmsb_notX.1.symm, (hS6_notX sa hsa).1.symm, hr3_notX.1.symm]
            have hx1_notB : x1 ∉ M_base.biUnion id := by
              rw [hMb_bi]; simp [(hS6_notX sb hsb).2.symm, hmsb_notX.2.symm, (hS6_notX sa hsa).2.symm, hr3_notX.2.symm]
            obtain ⟨M0, hM0, hMb_sub, hx0M0, hx1M0, hY1, hY8⟩ := hfinish_M0 M_base m0 m1 hMb hx0_notB hx1_notB
              hm1_ne0.symm (mem_sdiff.mpr ⟨hm0_mem, hm0_notB⟩) (mem_sdiff.mpr ⟨hm1_mem, hm1_notB⟩)
            exact ⟨M0, hM0, ⟨hx0M0, hx1M0, fun s hs => by
              rw [hS6_ab] at hs; simp only [mem_insert, mem_singleton] at hs
              rcases hs with rfl | rfl
              · exact biUnion_subset_biUnion_of_subset_left id hMb_sub (by rw [hMb_bi]; simp)
              · exact biUnion_subset_biUnion_of_subset_left id hMb_sub (by rw [hMb_bi]; simp)⟩,
              fun sa' hsa' sb' hsb' hne he => (hno12 sa' hsa' sb' hsb' hne he).elim,
              fun h => by omega, hY1, hY8⟩
          · push Not at hex_sr
            have hS6_nb_sub_N : ∀ s ∈ S6, nb (remaining M A') s \ T.1 ⊆ N \ T.1 := fun s hs z hz => by
              have hz_nb := (mem_sdiff.mp hz).1; have hz_nT := (mem_sdiff.mp hz).2
              refine mem_sdiff.mpr ⟨?_, hz_nT⟩
              by_contra hzN
              have hz_notX : z ∉ X2 := fun hm => by
                simp only [X2, mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl
                · exact hS6_notN s hs (mem_union_left _ (mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hz_nb)))
                · exact hS6_notN s hs (mem_union_right _ (mem_nb.mpr (by rw [Finset.pair_comm]; exact mem_nb.mp hz_nb)))
              have hzR : z ∈ R01 := mem_sdiff.mpr ⟨mem_univ _, fun hm => by rcases mem_union.mp hm with h | h; exact hz_notX h; exact hzN h⟩
              by_cases hzS : z ∈ S6
              · exact hno12 s hs z hzS (fun h => not_self_nb h2rem s (h ▸ hz_nb)) (mem_nb.mp hz_nb)
              · exact hex_sr s hs z (mem_sdiff.mpr ⟨hzR, fun hm => by rcases mem_union.mp hm with h | h; exact hzS h; exact hz_nT h⟩) (mem_nb.mp hz_nb)
            have hNout_ge4 : 4 ≤ (N \ T.1).card := by
              by_contra hlt4; push Not at hlt4
              have h1' := card_sdiff_add_card_inter N T.1
              have h2' := card_le_card (inter_subset_right (s₁ := N) (s₂ := T.1))
              have hN7 : N.card = 7 := by omega
              have hT4 : T.1.card = 4 := by omega
              have hNT4 : (N ∩ T.1).card = 4 := by omega
              have hTsubN : T.1 ⊆ N := (eq_of_subset_of_card_le inter_subset_right (by omega) : N ∩ T.1 = T.1) ▸ inter_subset_left
              have hN1eq0 : N1 = N0 := (eq_of_subset_of_card_le (subset_union_right : N1 ⊆ N) (by rw [hN7, hN1c])).trans (eq_of_subset_of_card_le (subset_union_left : N0 ⊆ N) (by rw [hN7, hN0c])).symm
              have hR3 : R01.card = 3 := by omega
              have hRS1 : (R01 \ S6).card = 1 := by have := card_sdiff_add_card_eq_card hS6_sub_R01; omega
              obtain ⟨r3, hr3eq⟩ := card_eq_one.mp hRS1
              have hr3_mem : r3 ∈ R01 \ S6 := by rw [hr3eq]; simp
              have hr3R := (mem_sdiff.mp hr3_mem).1; have hr3nS := (mem_sdiff.mp hr3_mem).2
              have hr3nT : r3 ∉ T.1 := fun h => (mem_sdiff.mp hr3R).2 (mem_union_right _ (hTsubN h))
              have hr3_mem' : r3 ∈ R01 \ (S6 ∪ T.1) := mem_sdiff.mpr ⟨hr3R, fun hm => by rcases mem_union.mp hm with h | h; exact hr3nS h; exact hr3nT h⟩
              have hr3_notX : r3 ≠ x0 ∧ r3 ≠ x1 := ⟨fun h => (mem_sdiff.mp hr3R).2 (mem_union_left _ (by simp [X2, h])),
                                                     fun h => (mem_sdiff.mp hr3R).2 (mem_union_left _ (by simp [X2, h]))⟩
              have hr3_le5 : rdeg M A' r3 ≤ 5 := by
                have h6 := hle6' r3 hr3_notX.1 hr3_notX.2
                by_contra hgt; exact hr3nS (mem_filter.mpr ⟨mem_univ _, by omega⟩)
              exact hno_quad_edge L M hL hM c hc A' hA' hmin' hle7' hind' x0 x1 h01 hr0 hr1 hle6' i0 hi0 hi1 hN1eq0
                (fun y hy => hN_le5 y (mem_union_left _ hy)) s1 s2 r3 hs12
                (fun h => hr3nS (h ▸ hs1)) (fun h => hr3nS (h ▸ hs2))
                (hS6_notX s1 hs1).1 (hS6_notX s1 hs1).2 (hS6_notX s2 hs2).1 (hS6_notX s2 hs2).2 hr3_notX.1 hr3_notX.2
                (fun h => hS6_notN s1 hs1 (mem_union_left _ h)) (fun h => hS6_notN s2 hs2 (mem_union_left _ h))
                (fun h => (mem_sdiff.mp hr3R).2 (mem_union_right _ (mem_union_left _ h)))
                (mem_filter.mp hs1).2 (mem_filter.mp hs2).2 hr3_le5 he12 (hex_sr s1 hs1 r3 hr3_mem') (hex_sr s2 hs2 r3 hr3_mem')
            obtain ⟨ms1, hms1⟩ := card_pos.mp (by have := hS6_out_ge2 s1 hs1; omega : 0 < (nb (remaining M A') s1 \ T.1).card)
            obtain ⟨ms2, hms2⟩ := card_pos.mp (by
              have ha := hS6_out_ge2 s2 hs2; have hb := card_erase_sub_one (s := nb (remaining M A') s2 \ T.1) ms1
              omega : 0 < ((nb (remaining M A') s2 \ T.1).erase ms1).card)
            have hms1_nb := (mem_sdiff.mp hms1).1; have hms1_nT := (mem_sdiff.mp hms1).2
            have hms2_ne1 := (mem_erase.mp hms2).1
            have hms2_nb := (mem_sdiff.mp (mem_erase.mp hms2).2).1; have hms2_nT := (mem_sdiff.mp (mem_erase.mp hms2).2).2
            have hms1NT : ms1 ∈ N \ T.1 := hS6_nb_sub_N s1 hs1 hms1
            have hms2NT : ms2 ∈ N \ T.1 := hS6_nb_sub_N s2 hs2 (mem_erase.mp hms2).2
            have hms1N := (mem_sdiff.mp hms1NT).1; have hms2N := (mem_sdiff.mp hms2NT).1
            have hms1X : ms1 ≠ x0 ∧ ms1 ≠ x1 := ⟨fun h => disjoint_left.mp hdisj_X2_N (by simp [X2]) (h ▸ hms1N), fun h => disjoint_left.mp hdisj_X2_N (by simp [X2]) (h ▸ hms1N)⟩
            have hms2X : ms2 ≠ x0 ∧ ms2 ≠ x1 := ⟨fun h => disjoint_left.mp hdisj_X2_N (by simp [X2]) (h ▸ hms2N), fun h => disjoint_left.mp hdisj_X2_N (by simp [X2]) (h ▸ hms2N)⟩
            have hms1S : ms1 ≠ s1 ∧ ms1 ≠ s2 := ⟨fun h => hS6_notN s1 hs1 (h ▸ hms1N), fun h => hS6_notN s2 hs2 (h ▸ hms1N)⟩
            have hms2S : ms2 ≠ s1 ∧ ms2 ≠ s2 := ⟨fun h => hS6_notN s1 hs1 (h ▸ hms2N), fun h => hS6_notN s2 hs2 (h ▸ hms2N)⟩
            let M_base : S := {({s1, ms1} : B), ({s2, ms2} : B)}
            have hMb : IsMatchIn (remaining M A') (univ \ T.1) M_base := by
              have h1' := isMatchIn_insert_edge (isMatchIn_empty _ _) (mem_nb.mp hms2_nb)
                (mem_sdiff.mpr ⟨mem_univ _, hS6_notT s2 hs2⟩) (mem_sdiff.mpr ⟨mem_univ _, hms2_nT⟩) (fun _ h => (notMem_empty _ h).elim)
              exact isMatchIn_insert_edge h1' (mem_nb.mp hms1_nb)
                (mem_sdiff.mpr ⟨mem_univ _, hS6_notT s1 hs1⟩) (mem_sdiff.mpr ⟨mem_univ _, hms1_nT⟩) fun f hf => by
                  rw [mem_singleton] at hf; subst hf; simp [hs12, hms2S.1.symm, hms1S.2, hms2_ne1.symm]
            have hMb_bi : M_base.biUnion id = {s1, ms1, s2, ms2} := by
              ext z; simp only [M_base, mem_biUnion, id_eq, mem_insert, mem_singleton]
              exact ⟨fun ⟨_, h, hz⟩ => by rcases h with rfl | rfl <;> simp only [mem_insert, mem_singleton] at hz <;> rcases hz with rfl | rfl <;> simp,
                     fun h => by rcases h with rfl | rfl | rfl | rfl; exact ⟨_, Or.inl rfl, by simp⟩; exact ⟨_, Or.inl rfl, by simp⟩; exact ⟨_, Or.inr rfl, by simp⟩; exact ⟨_, Or.inr rfl, by simp⟩⟩
            let Rem : B := (N \ T.1) \ {ms1, ms2}
            have hRem_ge2 : 2 ≤ Rem.card := by
              have hsub : ({ms1, ms2} : B) ⊆ N \ T.1 := fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
              have := card_sdiff_add_card_eq_card hsub; change Rem.card + ({ms1, ms2} : B).card = (N \ T.1).card at this; rw [card_pair hms2_ne1.symm] at this; omega
            have hRem0 : (Rem ∩ N0).Nonempty := by
              apply card_pos.mp
              have hsub : N0 \ T.1 ⊆ (Rem ∩ N0) ∪ {ms1, ms2} := fun z hz => by
                by_cases hm : z ∈ ({ms1, ms2} : B); exact mem_union_right _ hm
                exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩, hm⟩, (mem_sdiff.mp hz).1⟩)
              have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hms2_ne1.symm] at this; omega
            have hRem1 : (Rem ∩ N1).Nonempty := by
              apply card_pos.mp
              have hsub : N1 \ T.1 ⊆ (Rem ∩ N1) ∪ {ms1, ms2} := fun z hz => by
                by_cases hm : z ∈ ({ms1, ms2} : B); exact mem_union_right _ hm
                exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩, hm⟩, (mem_sdiff.mp hz).1⟩)
              have := (card_le_card hsub).trans (card_union_le _ _); rw [card_pair hms2_ne1.symm] at this; omega
            have hRem_un : (Rem ∩ N0) ∪ (Rem ∩ N1) = Rem := by
              rw [← inter_union_distrib_left]; exact inter_eq_left.mpr (sdiff_subset.trans sdiff_subset)
            obtain ⟨m0, m1, hm01, hm0R0, hm1R1⟩ := two_hall_match hRem0 hRem1 (by rw [hRem_un]; exact hRem_ge2)
            have hm0Rem := (mem_inter.mp hm0R0).1; have hm0N0 := (mem_inter.mp hm0R0).2
            have hm1Rem := (mem_inter.mp hm1R1).1; have hm1N1 := (mem_inter.mp hm1R1).2
            have hm0nT : m0 ∉ T.1 := (mem_sdiff.mp (mem_sdiff.mp hm0Rem).1).2
            have hm1nT : m1 ∉ T.1 := (mem_sdiff.mp (mem_sdiff.mp hm1Rem).1).2
            have hm0_notms : m0 ≠ ms1 ∧ m0 ≠ ms2 := by have h := (mem_sdiff.mp hm0Rem).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
            have hm1_notms : m1 ≠ ms1 ∧ m1 ≠ ms2 := by have h := (mem_sdiff.mp hm1Rem).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
            have hm0_notB : m0 ∉ M_base.biUnion id := by
              rw [hMb_bi]; simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => hS6_notN s1 hs1 (h ▸ mem_union_left _ hm0N0), hm0_notms.1,
                     fun h => hS6_notN s2 hs2 (h ▸ mem_union_left _ hm0N0), hm0_notms.2⟩
            have hm1_notB : m1 ∉ M_base.biUnion id := by
              rw [hMb_bi]; simp only [mem_insert, mem_singleton, not_or]
              exact ⟨fun h => hS6_notN s1 hs1 (h ▸ mem_union_right _ hm1N1), hm1_notms.1,
                     fun h => hS6_notN s2 hs2 (h ▸ mem_union_right _ hm1N1), hm1_notms.2⟩
            have hx0_notB : x0 ∉ M_base.biUnion id := by
              rw [hMb_bi]; simp [(hS6_notX s1 hs1).1.symm, hms1X.1.symm, (hS6_notX s2 hs2).1.symm, hms2X.1.symm]
            have hx1_notB : x1 ∉ M_base.biUnion id := by
              rw [hMb_bi]; simp [(hS6_notX s1 hs1).2.symm, hms1X.2.symm, (hS6_notX s2 hs2).2.symm, hms2X.2.symm]
            obtain ⟨M0, hM0, hMb_sub, hx0M0, hx1M0, hY1, hY8⟩ := hfinish_M0 M_base m0 m1 hMb hx0_notB hx1_notB
              hm01 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hm0N0, hm0nT⟩, hm0_notB⟩) (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hm1N1, hm1nT⟩, hm1_notB⟩)
            exact ⟨M0, hM0, ⟨hx0M0, hx1M0, fun s hs => by
              rw [hS6eq] at hs; simp only [mem_insert, mem_singleton] at hs
              rcases hs with rfl | rfl
              · exact biUnion_subset_biUnion_of_subset_left id hMb_sub (by rw [hMb_bi]; simp)
              · exact biUnion_subset_biUnion_of_subset_left id hMb_sub (by rw [hMb_bi]; simp)⟩,
              fun sa' hsa' sb' hsb' hne he => (hno12 sa' hsa' sb' hsb' hne he).elim,
              fun h => by omega, hY1, hY8⟩
    obtain ⟨M0, hM0, ⟨hx0M0, hx1M0, hS6M0⟩, hS6_edge_in, hS61_no_r, hY5_out_le1, hY5_out_zero8⟩ := hex_M0
    -- 5. Extend M0 to maximal matching M6 on univ \ T.1!
    obtain ⟨M6, hM0_sub_M6, hM6, hM6_max⟩ := extend_maximal_matching (remaining M A') h2rem (univ \ T.1) M0 hM0
    have hM0_bi_sub : M0.biUnion id ⊆ M6.biUnion id := biUnion_subset_biUnion_of_subset_left id hM0_sub_M6
    let E' := remaining M A' \ (Mi0 ∪ M6)
    have hdeg_le : ∀ v : V, PairDegree E' v ≤ rdeg M A' v := fun v => card_le_card (filter_subset_filter _ sdiff_subset)
    have hdeg_M6_drop : ∀ v : V, v ∈ M6.biUnion id → PairDegree E' v + 1 ≤ rdeg M A' v := fun v hv => by
      obtain ⟨e, heM6, hve⟩ := mem_biUnion_id.mp hv
      exact pairDegree_sdiff_one (hM6.1 heM6) (mem_union_right _ heM6) hve
    have hdeg_Mi0_drop : ∀ v : V, v ∈ Mi0.biUnion id → PairDegree E' v + 1 ≤ rdeg M A' v := fun v hv => by
      obtain ⟨e, heMi0, hve⟩ := mem_biUnion_id.mp hv
      exact pairDegree_sdiff_one (hMi0.1 heMi0) (mem_union_left _ heMi0) hve
    have hdeg_le5 : ∀ v : V, PairDegree E' v ≤ 5 := fun v => by
      by_cases hv0 : v = x0
      · rw [hv0]
        obtain ⟨e2, he2M6, hx0e2⟩ := mem_biUnion_id.mp (hM0_bi_sub hx0M0)
        have hne : ({x0, t0} : B) ≠ e2 := fun h => (mem_sdiff.mp (hM6.2.1 e2 he2M6 (by rw [← h]; simp))).2 ht0T
        have h2' := pairDegree_sdiff_two (F := Mi0 ∪ M6) (v := x0) (mem_nb.mp ht0N0) (hM6.1 he2M6)
          (mem_union_left M6 (by simp [Mi0] : ({x0, t0} : B) ∈ Mi0)) (mem_union_right Mi0 he2M6) (by simp) hx0e2 hne
        change PairDegree E' x0 + 2 ≤ rdeg M A' x0 at h2'; omega
      · by_cases hv1 : v = x1
        · rw [hv1]
          obtain ⟨e2, he2M6, hx1e2⟩ := mem_biUnion_id.mp (hM0_bi_sub hx1M0)
          have hne : ({x1, t1} : B) ≠ e2 := fun h => (mem_sdiff.mp (hM6.2.1 e2 he2M6 (by rw [← h]; simp))).2 ht1T
          have h2' := pairDegree_sdiff_two (F := Mi0 ∪ M6) (v := x1) (mem_nb.mp ht1N1) (hM6.1 he2M6)
            (mem_union_left M6 (by simp [Mi0] : ({x1, t1} : B) ∈ Mi0)) (mem_union_right Mi0 he2M6) (by simp) hx1e2 hne
          change PairDegree E' x1 + 2 ≤ rdeg M A' x1 at h2'; omega
        · by_cases hvS : v ∈ S6
          · have := hdeg_M6_drop v (hM0_bi_sub (hS6M0 v hvS)); have := (mem_filter.mp hvS).2; omega
          · have h6 := hle6' v hv0 hv1
            have h5 : rdeg M A' v ≤ 5 := by by_contra hgt; exact hvS (mem_filter.mpr ⟨mem_univ _, by omega⟩)
            exact (hdeg_le v).trans h5
    -- 6. Verify IsForestOn E' X5'!
    let X5' := univ.filter fun v => PairDegree E' v = 5
    have h2E' : ∀ e ∈ E', e.card = 2 := fun e he => h2rem e (mem_sdiff.mp he).1
    have hX5_notM6 : ∀ v ∈ X5', v ∉ X2 → v ∉ S6 → v ∉ M6.biUnion id := fun v hv hvX hvS hvM => by
      have hv5 := (mem_filter.mp hv).2
      have hdrop := hdeg_M6_drop v hvM
      have h6 := hle6' v (fun h => hvX (by simp [X2, h])) (fun h => hvX (by simp [X2, h]))
      have h5 : rdeg M A' v ≤ 5 := by by_contra hgt; exact hvS (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      omega
    have hX5_notMi0 : ∀ v ∈ X5', v ∉ X2 → v ∉ S6 → v ∉ Mi0.biUnion id := fun v hv hvX hvS hvM => by
      have hv5 := (mem_filter.mp hv).2
      have hdrop := hdeg_Mi0_drop v hvM
      have h6 := hle6' v (fun h => hvX (by simp [X2, h])) (fun h => hvX (by simp [X2, h]))
      have h5 : rdeg M A' v ≤ 5 := by by_contra hgt; exact hvS (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      omega
    have hX5_N_is_Y5 : ∀ v ∈ X5', v ∈ N → v ∈ Y5 := fun v hv hvN => by
      have hv5 := (mem_filter.mp hv).2; have h1' := hdeg_le v; have h2' := hN_le5 v hvN
      exact mem_filter.mpr ⟨hvN, by omega⟩
    have hX5N_le1 : (X5' ∩ N).card ≤ 1 := by
      rcases hY5_T_cov with hcovT | ⟨y2, hy2, hcovT2, hY5_sdiff0, _⟩
      · have hsub : X5' ∩ N ⊆ (Y5 \ T.1) \ M0.biUnion id := fun z hz => by
          have hzX5 := (mem_inter.mp hz).1; have hzN := (mem_inter.mp hz).2
          have hzY5 : z ∈ Y5 := hX5_N_is_Y5 z hzX5 hzN
          have hznotX : z ∉ X2 := fun h => disjoint_left.mp hdisj_X2_N h hzN
          have hznotS : z ∉ S6 := fun h => hS6_notN z h hzN
          have hznT : z ∉ T.1 := fun hzT => by
            rcases hcovT z (mem_inter.mpr ⟨hzY5, hzT⟩) with rfl | rfl
            · exact hX5_notMi0 z hzX5 hznotX hznotS (mem_biUnion_id.mpr ⟨({x0, z} : B), by simp [Mi0], by simp⟩)
            · exact hX5_notMi0 z hzX5 hznotX hznotS (mem_biUnion_id.mpr ⟨({x1, z} : B), by simp [Mi0], by simp⟩)
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzY5, hznT⟩, fun hm => hX5_notM6 z hzX5 hznotX hznotS (hM0_bi_sub hm)⟩
        exact (card_le_card hsub).trans hY5_out_le1
      · have hsub : X5' ∩ N ⊆ {y2} := fun z hz => by
          have hzX5 := (mem_inter.mp hz).1; have hzN := (mem_inter.mp hz).2
          have hzY5 : z ∈ Y5 := hX5_N_is_Y5 z hzX5 hzN
          have hznotX : z ∉ X2 := fun h => disjoint_left.mp hdisj_X2_N h hzN
          have hznotS : z ∉ S6 := fun h => hS6_notN z h hzN
          have hzT : z ∈ T.1 := by by_contra hznT; have : z ∈ Y5 \ T.1 := mem_sdiff.mpr ⟨hzY5, hznT⟩; rw [hY5_sdiff0] at this; exact notMem_empty _ this
          rcases hcovT2 z (mem_inter.mpr ⟨hzY5, hzT⟩) with rfl | rfl | rfl
          · exact (hX5_notMi0 z hzX5 hznotX hznotS (mem_biUnion_id.mpr ⟨({x0, z} : B), by simp [Mi0], by simp⟩)).elim
          · exact (hX5_notMi0 z hzX5 hznotX hznotS (mem_biUnion_id.mpr ⟨({x1, z} : B), by simp [Mi0], by simp⟩)).elim
          · simp
        exact (card_le_card hsub).trans (by simp)
    have hX5N_zero8 : N.card ≤ 8 → X5' ∩ N = ∅ := fun h8 => eq_empty_iff_forall_notMem.mpr fun z hz => by
      have hzX5 := (mem_inter.mp hz).1; have hzN := (mem_inter.mp hz).2
      have hzY5 : z ∈ Y5 := hX5_N_is_Y5 z hzX5 hzN
      have hznotX : z ∉ X2 := fun h => disjoint_left.mp hdisj_X2_N h hzN
      have hznotS : z ∉ S6 := fun h => hS6_notN z h hzN
      by_cases hzT : z ∈ T.1
      · rcases hY5_T_cov with hcovT | ⟨_, _, _, _, h9⟩
        · rcases hcovT z (mem_inter.mpr ⟨hzY5, hzT⟩) with rfl | rfl
          · exact hX5_notMi0 z hzX5 hznotX hznotS (mem_biUnion_id.mpr ⟨({x0, z} : B), by simp [Mi0], by simp⟩)
          · exact hX5_notMi0 z hzX5 hznotX hznotS (mem_biUnion_id.mpr ⟨({x1, z} : B), by simp [Mi0], by simp⟩)
        · omega
      · have hmem : z ∈ (Y5 \ T.1) \ M0.biUnion id :=
          mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzY5, hzT⟩, fun hm => hX5_notM6 z hzX5 hznotX hznotS (hM0_bi_sub hm)⟩
        rw [hY5_out_zero8 h8] at hmem; exact notMem_empty _ hmem
    have hfor : IsForestOn E' X5' := by
      intro X hXsub hXne
      by_cases hXX2 : (X ∩ X2).Nonempty
      · obtain ⟨v, hv⟩ := hXX2
        have hvX := (mem_inter.mp hv).1; have hvX2 := (mem_inter.mp hv).2
        refine ⟨v, hvX, ?_⟩
        rw [deg_in_eq_nb_inter h2E' hvX]
        have hsub : nb E' v ∩ X ⊆ X5' ∩ N := fun u hu => by
          have hunb := (mem_inter.mp hu).1; have huX := (mem_inter.mp hu).2
          have hrem : ({v, u} : B) ∈ remaining M A' := (mem_sdiff.mp (mem_nb.mp hunb)).1
          have huN : u ∈ N := by
            simp only [X2, mem_insert, mem_singleton] at hvX2
            rcases hvX2 with rfl | rfl
            · exact mem_union_left _ (mem_nb.mpr hrem)
            · exact mem_union_right _ (mem_nb.mpr hrem)
          exact mem_inter.mpr ⟨hXsub huX, huN⟩
        exact (card_le_card hsub).trans hX5N_le1
      · have hX_notX2 : ∀ v ∈ X, v ∉ X2 := fun v hv hv2 => hXX2 ⟨v, mem_inter.mpr ⟨hv, hv2⟩⟩
        by_cases hN9 : 9 ≤ N.card
        · have hsub : X ⊆ (X5' ∩ N) ∪ R01 := fun z hz => by
            by_cases hzN : z ∈ N; exact mem_union_left _ (mem_inter.mpr ⟨hXsub hz, hzN⟩)
            exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, fun hm => by rcases mem_union.mp hm with h | h; exact hX_notX2 z hz h; exact hzN h⟩)
          have hXle2 : X.card ≤ 2 := by have := (card_le_card hsub).trans (card_union_le _ _); omega
          obtain ⟨v, hvX⟩ := hXne
          refine ⟨v, hvX, ?_⟩
          rw [deg_in_eq_nb_inter h2E' hvX]
          have hsub2 : nb E' v ∩ X ⊆ X.erase v := fun u hu =>
            mem_erase.mpr ⟨fun h => not_self_nb h2E' v (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩
          have hle := card_le_card hsub2; rw [card_erase_of_mem hvX] at hle; omega
        · have h8 : N.card ≤ 8 := by omega
          have hX_sub_R01 : X ⊆ R01 := fun z hz => mem_sdiff.mpr ⟨mem_univ _, fun hm => by
            rcases mem_union.mp hm with hX2 | hN
            · exact hX_notX2 z hz hX2
            · have : z ∈ X5' ∩ N := mem_inter.mpr ⟨hXsub hz, hN⟩; rw [hX5N_zero8 h8] at this; exact notMem_empty _ this⟩
          by_cases hXle2 : X.card ≤ 2
          · obtain ⟨v, hvX⟩ := hXne
            refine ⟨v, hvX, ?_⟩
            rw [deg_in_eq_nb_inter h2E' hvX]
            have hsub2 : nb E' v ∩ X ⊆ X.erase v := fun u hu =>
              mem_erase.mpr ⟨fun h => not_self_nb h2E' v (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩
            have hle := card_le_card hsub2; rw [card_erase_of_mem hvX] at hle; omega
          · have hX3 : X.card = 3 := le_antisymm ((card_le_card hX_sub_R01).trans hR01_le3) (by omega)
            have hXeqR : X = R01 := eq_of_subset_of_card_le hX_sub_R01 (by omega)
            have hR_sub_X5 : R01 ⊆ X5' := hXeqR ▸ hXsub
            have hmiss : ∃ a ∈ R01, ∃ b ∈ R01, a ≠ b ∧ ({a, b} : B) ∉ E' := by
              by_cases hRT2 : 2 ≤ (R01 ∩ T.1).card
              · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (R01 ∩ T.1).card)
                exact ⟨a, (mem_inter.mp ha).1, b, (mem_inter.mp hb).1, hab,
                  fun he => hno_T_edge a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 (mem_sdiff.mp he).1⟩
              · by_cases hRO2 : 2 ≤ (R01 \ (S6 ∪ T.1)).card
                · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (R01 \ (S6 ∪ T.1)).card)
                  have haR := (mem_sdiff.mp ha).1; have hbR := (mem_sdiff.mp hb).1
                  have ha_notS : a ∉ S6 := fun h => (mem_sdiff.mp ha).2 (mem_union_left _ h)
                  have hb_notS : b ∉ S6 := fun h => (mem_sdiff.mp hb).2 (mem_union_left _ h)
                  have ha_notT : a ∉ T.1 := fun h => (mem_sdiff.mp ha).2 (mem_union_right _ h)
                  have hb_notT : b ∉ T.1 := fun h => (mem_sdiff.mp hb).2 (mem_union_right _ h)
                  have ha_notX : a ∉ X2 := fun h => (mem_sdiff.mp haR).2 (mem_union_left _ h)
                  have hb_notX : b ∉ X2 := fun h => (mem_sdiff.mp hbR).2 (mem_union_left _ h)
                  have ha_notM6 := hX5_notM6 a (hR_sub_X5 haR) ha_notX ha_notS
                  have hb_notM6 := hX5_notM6 b (hR_sub_X5 hbR) hb_notX hb_notS
                  refine ⟨a, haR, b, hbR, hab, fun he => ?_⟩
                  have hrem := (mem_sdiff.mp he).1
                  have hsub : ({a, b} : B) ⊆ univ \ T.1 := fun z hz => by
                    simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mem_sdiff.mpr ⟨mem_univ _, by assumption⟩
                  have hdisj : Disjoint ({a, b} : B) (M6.biUnion id) := disjoint_left.mpr fun z hz hm => by
                    simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact ha_notM6 hm; exact hb_notM6 hm
                  exact hM6_max ({a, b} : B) hrem hsub hdisj
                · have hR3 : R01.card = 3 := by rw [← hXeqR]; exact hX3
                  have hRcov : R01 ⊆ S6 ∪ (R01 ∩ T.1) ∪ (R01 \ (S6 ∪ T.1)) := fun z hz => by
                    by_cases hzS : z ∈ S6; exact mem_union_left _ (mem_union_left _ hzS)
                    by_cases hzT : z ∈ T.1; exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hz, hzT⟩))
                    exact mem_union_right _ (mem_sdiff.mpr ⟨hz, fun hm => by rcases mem_union.mp hm with h | h; exact hzS h; exact hzT h⟩)
                  have hcov_card := (card_le_card hRcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
                  by_cases hS6_2 : S6.card = 2
                  · obtain ⟨s1, s2, hs12, hS6eq⟩ := card_eq_two.mp hS6_2
                    have hs1 : s1 ∈ S6 := by rw [hS6eq]; simp
                    have hs2 : s2 ∈ S6 := by rw [hS6eq]; simp
                    refine ⟨s1, hS6_sub_R01 hs1, s2, hS6_sub_R01 hs2, hs12, fun he => ?_⟩
                    have hrem := (mem_sdiff.mp he).1
                    exact (mem_sdiff.mp he).2 (mem_union_right _ (hM0_sub_M6 (hS6_edge_in s1 hs1 s2 hs2 hs12 hrem)))
                  · have hS6_1 : S6.card = 1 := by omega
                    have hRO_1 : (R01 \ (S6 ∪ T.1)).card = 1 := by omega
                    obtain ⟨s1, hs1eq⟩ := card_eq_one.mp hS6_1
                    obtain ⟨r2, hr2eq⟩ := card_eq_one.mp hRO_1
                    have hs1 : s1 ∈ S6 := by rw [hs1eq]; simp
                    have hr2 : r2 ∈ R01 \ (S6 ∪ T.1) := by rw [hr2eq]; simp
                    have hr2R := (mem_sdiff.mp hr2).1
                    have hr2_notS : r2 ∉ S6 := fun h => (mem_sdiff.mp hr2).2 (mem_union_left _ h)
                    have hr2_notX : r2 ∉ X2 := fun h => (mem_sdiff.mp hr2R).2 (mem_union_left _ h)
                    have hr2_notM0 : r2 ∉ M0.biUnion id := fun hm => hX5_notM6 r2 (hR_sub_X5 hr2R) hr2_notX hr2_notS (hM0_bi_sub hm)
                    refine ⟨s1, hS6_sub_R01 hs1, r2, hr2R, fun h => hr2_notS (h ▸ hs1), fun he => ?_⟩
                    exact hS61_no_r hS6_1 hRO_1 s1 hs1 r2 (mem_sdiff.mpr ⟨hr2, hr2_notM0⟩) (mem_sdiff.mp he).1
            obtain ⟨a, haR, b, hbR, hab, hnoab⟩ := hmiss
            have haX : a ∈ X := hXeqR.symm ▸ haR
            have hbX : b ∈ X := hXeqR.symm ▸ hbR
            refine ⟨a, haX, ?_⟩
            rw [deg_in_eq_nb_inter h2E' haX]
            have hsub2 : nb E' a ∩ X ⊆ (X.erase a).erase b := fun u hu =>
              mem_erase.mpr ⟨fun h => hnoab (h ▸ mem_nb.mp (mem_inter.mp hu).1),
                mem_erase.mpr ⟨fun h => not_self_nb h2E' a (h ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩⟩
            have hle := card_le_card hsub2
            rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbX⟩), card_erase_of_mem haX] at hle; omega
    exact absorb_one_block hM hc hA' hTblk hMi0 hMi0_ok hM6 hdeg_le5 hfor
  -- Pick the 2 unique vertices x0, x1 in S7(A) and apply H1!
  let S7 := univ.filter fun v : V => rdeg M A v = 7
  obtain ⟨x0, x1, h01, hS7eq⟩ := card_eq_two.mp (show S7.card = 2 from hS7eq2)
  have hr0 : rdeg M A x0 = 7 := (mem_filter.mp (by rw [hS7eq]; simp : x0 ∈ S7)).2
  have hr1 : rdeg M A x1 = 7 := (mem_filter.mp (by rw [hS7eq]; simp : x1 ∈ S7)).2
  have hle6 : ∀ v : V, v ≠ x0 → v ≠ x1 → rdeg M A v ≤ 6 := fun v hv0 hv1 => by
    have h7 := hle7 v
    by_contra hgt
    have hvS : v ∈ S7 := mem_filter.mpr ⟨mem_univ _, by omega⟩
    rw [hS7eq] at hvS; simp only [mem_insert, mem_singleton] at hvS
    rcases hvS with rfl | rfl; exact hv0 rfl; exact hv1 rfl
  exact h1 L M hL hM c hc hno_common A hA hmin hle7 hind x0 x1 h01 hr0 hr1 hle6

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
