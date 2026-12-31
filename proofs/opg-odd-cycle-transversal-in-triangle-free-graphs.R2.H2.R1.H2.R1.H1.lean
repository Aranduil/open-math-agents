import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Classification of twin-free maximal triangle-free graphs on at most 7 vertices:
-- every such graph is either bipartite (maximum degree n - 1) or C5 (order 5),
-- and hence admits a 5-bit Hamming-distance-at-least-4 coloring (clebschHom G).

namespace OMA.P_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1_H1

open Finset SimpleGraph
open scoped Classical

private def clebschHom {U : Type} (G : SimpleGraph U) : Prop :=
  ∃ φ : U → Fin 5 → Bool,
    ∀ i j : U, G.Adj i j → ∀ k₁ k₂ : Fin 5, φ i k₁ = φ j k₁ → φ i k₂ = φ j k₂ → k₁ = k₂

private lemma not_adj_of_cf3 {V : Type} {G : SimpleGraph V} (hg : G.CliqueFree 3)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c :=
  fun hbc => G.isIndepSet_neighborSet_of_triangleFree hg a hab hac hbc.ne hbc

private lemma exists_common {V : Type} [Fintype V] {G : SimpleGraph V}
    (hmax : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    {a b : V} (hne : a ≠ b) (hnadj : ¬ G.Adj a b) :
    ∃ c : V, G.Adj a c ∧ G.Adj b c := by
  let G' : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    symm := by
      constructor
      intro x y h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    loopless := by
      constructor
      intro x h
      rcases h with h | ⟨rfl, hab⟩ | ⟨rfl, hba⟩
      · exact G.loopless.irrefl x h
      · exact hne hab
      · exact hne hba.symm
  }
  have hle : G ≤ G' := fun _ _ h => Or.inl h
  have hnle : ¬ G' ≤ G := fun h => hnadj (h (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hncf : ¬ G'.CliqueFree 3 := fun hcf => hnle (hmax.2 hcf hle)
  unfold SimpleGraph.CliqueFree at hncf
  push Not at hncf
  obtain ⟨t, ht⟩ := hncf
  have hng : ¬ G.IsNClique 3 t := hmax.1 t
  rw [isNClique_iff] at ht hng
  obtain ⟨hcl, hcard⟩ := ht
  have hncl : ¬ G.IsClique (t : Set V) := fun h => hng ⟨h, hcard⟩
  unfold SimpleGraph.IsClique Set.Pairwise at hncl
  push Not at hncl
  obtain ⟨x, hxt, y, hyt, hxy, hnxy⟩ := hncl
  have hxy' : G'.Adj x y := hcl hxt hyt hxy
  have hab_in : a ∈ t ∧ b ∈ t := by
    rcases hxy' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hnxy h).elim
    · exact ⟨hxt, hyt⟩
    · exact ⟨hyt, hxt⟩
  have hnsub : ¬ t ⊆ ({a, b} : Finset V) := by
    intro hsub
    have hc := card_le_card hsub
    rw [hcard, card_pair hne] at hc
    omega
  obtain ⟨c, hct, hcab⟩ := Finset.not_subset.mp hnsub
  simp only [mem_insert, mem_singleton, not_or] at hcab
  have hac' : G'.Adj a c := hcl hab_in.1 hct (Ne.symm hcab.1)
  have hbc' : G'.Adj b c := hcl hab_in.2 hct (Ne.symm hcab.2)
  have hac : G.Adj a c := by
    rcases hac' with h | ⟨_, hcb⟩ | ⟨_, hca⟩
    · exact h
    · exact (hcab.2 hcb).elim
    · exact (hcab.1 hca).elim
  have hbc : G.Adj b c := by
    rcases hbc' with h | ⟨_, hcb⟩ | ⟨_, hca⟩
    · exact h
    · exact (hcab.2 hcb).elim
    · exact (hcab.1 hca).elim
  exact ⟨c, hac, hbc⟩

private def c5Vec : ℕ → Fin 5 → Bool
  | 0, _ => false
  | 1, ⟨0, _⟩ => false
  | 1, _ => true
  | 2, ⟨0, _⟩ => true
  | 2, ⟨4, _⟩ => true
  | 2, _ => false
  | 3, ⟨2, _⟩ => true
  | 3, ⟨3, _⟩ => true
  | 3, _ => false
  | _, ⟨2, _⟩ => false
  | _, _ => true

private lemma c5_edge_ok :
    ∀ p ∈ ([(0, 1), (1, 0), (0, 4), (4, 0), (1, 2), (2, 1),
            (2, 3), (3, 2), (3, 4), (4, 3)] : List (ℕ × ℕ)),
      ∀ k₁ k₂ : Fin 5,
        c5Vec p.1 k₁ = c5Vec p.2 k₁ → c5Vec p.1 k₂ = c5Vec p.2 k₂ → k₁ = k₂ := by
  decide +kernel

theorem clebsch_of_le_seven (V : Type) [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 7)
    (hmax : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (hinj : Function.Injective G.neighborSet) :
    clebschHom G := by
  by_cases hemp : IsEmpty V
  · exact ⟨fun v => (hemp.false v).elim, fun i => (hemp.false i).elim⟩
  rw [not_isEmpty_iff] at hemp
  let N (v : V) : Finset V := univ.filter (G.Adj v)
  obtain ⟨v₀, _, hv₀_max⟩ := exists_max_image univ (fun v => (N v).card) univ_nonempty
  let A : Finset V := N v₀
  let d : ℕ := A.card
  let R : Finset V := univ \ insert v₀ A
  let r : ℕ := R.card
  have hv₀A : v₀ ∉ A := by simp [A, N]
  have hins_card : (insert v₀ A).card = d + 1 := card_insert_of_notMem hv₀A
  have hpart_univ : ∀ x : V, x = v₀ ∨ x ∈ A ∨ x ∈ R := by
    intro x
    by_cases hx0 : x = v₀
    · exact Or.inl hx0
    by_cases hxA : x ∈ A
    · exact Or.inr (Or.inl hxA)
    · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_univ x, by simp [hx0, hxA]⟩))
  have hr_add : r + (d + 1) = Fintype.card V := by
    have h := card_sdiff_add_card_eq_card (subset_univ (insert v₀ A))
    rw [hins_card, card_univ] at h
    exact h
  have hA_indep : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b := by
    intro a ha b hb
    exact not_adj_of_cf3 hmax.1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hR_not_v₀ : ∀ u ∈ R, u ≠ v₀ ∧ ¬ G.Adj v₀ u := by
    intro u hu
    have hni : u ∉ insert v₀ A := (mem_sdiff.mp hu).2
    simp only [mem_insert, not_or, A, N, mem_filter, mem_univ, true_and] at hni
    exact hni
  by_cases hr0 : r = 0
  · have hR_emp : R = ∅ := card_eq_zero.mp hr0
    refine ⟨fun x _ => decide (x = v₀), ?_⟩
    intro x y hxy k₁ _ hk₁ _
    rcases hpart_univ x with hx0 | hxA | hxR <;> rcases hpart_univ y with hy0 | hyA | hyR
    · exact (hxy.ne (hx0.trans hy0.symm)).elim
    · have hy_ne : y ≠ v₀ := fun h => hv₀A (h ▸ hyA)
      simp [hx0, hy_ne] at hk₁
    · simp [hR_emp] at hyR
    · have hx_ne : x ≠ v₀ := fun h => hv₀A (h ▸ hxA)
      simp [hx_ne, hy0] at hk₁
    · exact (hA_indep x hxA y hyA hxy).elim
    · simp [hR_emp] at hyR
    · simp [hR_emp] at hxR
    · simp [hR_emp] at hxR
    · simp [hR_emp] at hxR
  let NR (a : V) : Finset V := R.filter (G.Adj a)
  have inj_NR : ∀ a₁ ∈ A, ∀ a₂ ∈ A, NR a₁ = NR a₂ → a₁ = a₂ := by
    intro a₁ ha₁ a₂ ha₂ hNR
    apply hinj
    ext z
    simp only [mem_neighborSet]
    rcases hpart_univ z with hz0 | hzA | hzR
    · rw [hz0]
      exact ⟨fun _ => (mem_filter.mp ha₂).2.symm, fun _ => (mem_filter.mp ha₁).2.symm⟩
    · exact ⟨fun h => (hA_indep a₁ ha₁ z hzA h).elim, fun h => (hA_indep a₂ ha₂ z hzA h).elim⟩
    · have h1 : G.Adj a₁ z ↔ z ∈ NR a₁ := ⟨fun h => mem_filter.mpr ⟨hzR, h⟩, fun h => (mem_filter.mp h).2⟩
      have h2 : G.Adj a₂ z ↔ z ∈ NR a₂ := ⟨fun h => mem_filter.mpr ⟨hzR, h⟩, fun h => (mem_filter.mp h).2⟩
      rw [h1, h2, hNR]
  have dom_NR : ∀ a ∈ A, ∀ u ∈ R, u ∉ NR a → ∃ w ∈ NR a, G.Adj u w := by
    intro a ha u hu hun
    have hna : ¬ G.Adj a u := fun h => hun (mem_filter.mpr ⟨hu, h⟩)
    have hne : a ≠ u := fun h => (mem_sdiff.mp hu).2 (mem_insert_of_mem (h ▸ ha))
    obtain ⟨w, haw, huw⟩ := exists_common hmax hne hna
    rcases hpart_univ w with rfl | hwA | hwR
    · exact ((hR_not_v₀ u hu).2 huw.symm).elim
    · exact (hA_indep a ha w hwA haw).elim
    · exact ⟨w, mem_filter.mpr ⟨hwR, haw⟩, huw⟩
  have nonempty_NR : ∀ a ∈ A, (NR a).Nonempty := by
    obtain ⟨u₀, hu₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hr0)
    intro a ha
    by_cases h : u₀ ∈ NR a
    · exact ⟨u₀, h⟩
    · obtain ⟨w, hw, _⟩ := dom_NR a ha u₀ hu₀ h
      exact ⟨w, hw⟩
  have indep_NR : ∀ a ∈ A, ∀ x ∈ NR a, ∀ y ∈ NR a, ¬ G.Adj x y := by
    intro a _ x hx y hy
    exact not_adj_of_cf3 hmax.1 (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have card_NR_le : ∀ a ∈ A, (NR a).card + 1 ≤ d := by
    intro a ha
    have hv₀_not : v₀ ∉ NR a := fun h => (hR_not_v₀ v₀ (mem_filter.mp h).1).1 rfl
    have hsub : insert v₀ (NR a) ⊆ N a := by
      intro z hz
      rcases mem_insert.mp hz with hz0 | hz'
      · rw [hz0]
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.symm⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz').2⟩
    have hc := (card_le_card hsub).trans (hv₀_max a (mem_univ a))
    rw [card_insert_of_notMem hv₀_not] at hc
    omega
  have hit_A : ∀ u ∈ R, ∃ a ∈ A, u ∈ NR a := by
    intro u hu
    obtain ⟨hune, hunadj⟩ := hR_not_v₀ u hu
    obtain ⟨a, hv₀a, hua⟩ := exists_common hmax (Ne.symm hune) hunadj
    have ha : a ∈ A := mem_filter.mpr ⟨mem_univ a, hv₀a⟩
    exact ⟨a, ha, mem_filter.mpr ⟨hu, hua.symm⟩⟩
  have moore : r ≤ d * (d - 1) := by
    have h1 : r ≤ ∑ u ∈ R, (A.filter (fun a => u ∈ NR a)).card := by
      calc r = ∑ _u ∈ R, 1 := by simp [r]
        _ ≤ ∑ u ∈ R, (A.filter (fun a => u ∈ NR a)).card := by
          refine sum_le_sum fun u hu => ?_
          obtain ⟨a, ha, hua⟩ := hit_A u hu
          exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hua⟩⟩
    have h2 : (∑ u ∈ R, (A.filter (fun a => u ∈ NR a)).card) = ∑ a ∈ A, (NR a).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      have hsub : NR a ⊆ R := filter_subset _ R
      rw [← sum_filter]
      have heq : R.filter (fun u => u ∈ NR a) = NR a := by
        ext u
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun h => hsub h
      rw [heq]
      simp
    have h3 : (∑ a ∈ A, (NR a).card) ≤ d * (d - 1) := by
      calc (∑ a ∈ A, (NR a).card) ≤ ∑ _a ∈ A, (d - 1) :=
            sum_le_sum fun a ha => by have := card_NR_le a ha; omega
        _ = d * (d - 1) := by simp [d]
    omega
  have hd2 : 2 ≤ d := by
    by_contra hd1
    have : d * (d - 1) = 0 := by
      have : d ≤ 1 := by omega
      interval_cases d <;> rfl
    omega
  have hr2 : 2 ≤ r := by
    by_contra hr1
    have hr_eq1 : r = 1 := by omega
    obtain ⟨u₀, hR_eq⟩ := card_eq_one.mp hr_eq1
    have hNR_eq : ∀ a ∈ A, NR a = {u₀} := by
      intro a ha
      have hsub : NR a ⊆ {u₀} := hR_eq ▸ filter_subset _ R
      obtain ⟨w, hw⟩ := nonempty_NR a ha
      have hw0 : w = u₀ := mem_singleton.mp (hsub hw)
      ext z
      exact ⟨fun hz => hsub hz, fun hz => by rw [mem_singleton.mp hz, ← hw0]; exact hw⟩
    have h1lt : 1 < A.card := by change 1 < d; omega
    obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := one_lt_card.mp h1lt
    exact hne (inj_NR a₁ ha₁ a₂ ha₂ ((hNR_eq a₁ ha₁).trans (hNR_eq a₂ ha₂).symm))
  by_cases hr_is2 : r = 2
  · obtain ⟨u₁, u₂, hu12_ne, hR_eq⟩ := card_eq_two.mp hr_is2
    have hu1R : u₁ ∈ R := by rw [hR_eq]; simp
    have hu2R : u₂ ∈ R := by rw [hR_eq]; simp
    have hadj_u : G.Adj u₁ u₂ := by
      by_contra hnadj_u
      have hNR_both : ∀ a ∈ A, NR a = {u₁, u₂} := by
        intro a ha
        have hsub : NR a ⊆ {u₁, u₂} := hR_eq ▸ filter_subset _ R
        have hu1_in : u₁ ∈ NR a := by
          by_contra hnu1
          obtain ⟨w, hw, hu1w⟩ := dom_NR a ha u₁ hu1R hnu1
          rcases mem_insert.mp (hsub hw) with rfl | hw2
          · exact hu1w.ne rfl
          · rw [mem_singleton.mp hw2] at hu1w
            exact hnadj_u hu1w
        have hu2_in : u₂ ∈ NR a := by
          by_contra hnu2
          obtain ⟨w, hw, hu2w⟩ := dom_NR a ha u₂ hu2R hnu2
          rcases mem_insert.mp (hsub hw) with rfl | hw2
          · exact hnadj_u hu2w.symm
          · rw [mem_singleton.mp hw2] at hu2w
            exact hu2w.ne rfl
        exact Subset.antisymm hsub (insert_subset hu1_in (singleton_subset_iff.mpr hu2_in))
      have h1lt : 1 < A.card := by change 1 < d; omega
      obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := one_lt_card.mp h1lt
      exact hne (inj_NR a₁ ha₁ a₂ ha₂ ((hNR_both a₁ ha₁).trans (hNR_both a₂ ha₂).symm))
    have hNR_single : ∀ a ∈ A, NR a = {u₁} ∨ NR a = {u₂} := by
      intro a ha
      have hsub : NR a ⊆ {u₁, u₂} := hR_eq ▸ filter_subset _ R
      obtain ⟨w, hw⟩ := nonempty_NR a ha
      rcases mem_insert.mp (hsub hw) with hw1 | hw2
      · left
        rw [hw1] at hw
        refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.mpr hw)
        rcases mem_insert.mp (hsub hz) with hz1 | hz2
        · rw [hz1]; exact mem_singleton_self u₁
        · rw [mem_singleton.mp hz2] at hz
          exact (indep_NR a ha u₁ hw u₂ hz hadj_u).elim
      · right
        rw [mem_singleton.mp hw2] at hw
        refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.mpr hw)
        rcases mem_insert.mp (hsub hz) with rfl | hz2
        · exact (indep_NR a ha z hz u₂ hw hadj_u).elim
        · exact hz2
    have himg_sub : A.image NR ⊆ ({({u₁} : Finset V), {u₂}} : Finset (Finset V)) := by
      intro S hS
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hS
      rcases hNR_single a ha with h | h <;> simp [h]
    have hinjOn : Set.InjOn NR (A : Set V) := fun a₁ ha₁ a₂ ha₂ h => inj_NR a₁ ha₁ a₂ ha₂ h
    have hd_le2 : d ≤ 2 := by
      calc d = (A.image NR).card := (card_image_of_injOn hinjOn).symm
        _ ≤ ({({u₁} : Finset V), {u₂}} : Finset (Finset V)).card := card_le_card himg_sub
        _ ≤ 2 := card_insert_le _ _
    have hd_is2 : A.card = 2 := by change d = 2; omega
    obtain ⟨b₁, b₂, hb_ne, hA_eq⟩ := card_eq_two.mp hd_is2
    have hb1A : b₁ ∈ A := by rw [hA_eq]; simp
    have hb2A : b₂ ∈ A := by rw [hA_eq]; simp
    have hex_pair : ∃ a₁ a₂ : V, A = {a₁, a₂} ∧ a₁ ≠ a₂ ∧ NR a₁ = {u₁} ∧ NR a₂ = {u₂} := by
      rcases hNR_single b₁ hb1A with h1 | h1 <;> rcases hNR_single b₂ hb2A with h2 | h2
      · exact (hb_ne (inj_NR b₁ hb1A b₂ hb2A (h1.trans h2.symm))).elim
      · exact ⟨b₁, b₂, hA_eq, hb_ne, h1, h2⟩
      · refine ⟨b₂, b₁, ?_, hb_ne.symm, h2, h1⟩
        rw [hA_eq, pair_comm]
      · exact (hb_ne (inj_NR b₁ hb1A b₂ hb2A (h1.trans h2.symm))).elim
    obtain ⟨a₁, a₂, hA_pair, ha12_ne, hNR1, hNR2⟩ := hex_pair
    have ha1A : a₁ ∈ A := by rw [hA_pair]; simp
    have ha2A : a₂ ∈ A := by rw [hA_pair]; simp
    have hv0_ne_a1 : v₀ ≠ a₁ := fun h => hv₀A (h ▸ ha1A)
    have hv0_ne_a2 : v₀ ≠ a₂ := fun h => hv₀A (h ▸ ha2A)
    have hv0_ne_u1 : v₀ ≠ u₁ := (hR_not_v₀ u₁ hu1R).1.symm
    have hv0_ne_u2 : v₀ ≠ u₂ := (hR_not_v₀ u₂ hu2R).1.symm
    have ha1_ne_u1 : a₁ ≠ u₁ := fun h => (mem_sdiff.mp hu1R).2 (mem_insert_of_mem (h ▸ ha1A))
    have ha1_ne_u2 : a₁ ≠ u₂ := fun h => (mem_sdiff.mp hu2R).2 (mem_insert_of_mem (h ▸ ha1A))
    have ha2_ne_u1 : a₂ ≠ u₁ := fun h => (mem_sdiff.mp hu1R).2 (mem_insert_of_mem (h ▸ ha2A))
    have ha2_ne_u2 : a₂ ≠ u₂ := fun h => (mem_sdiff.mp hu2R).2 (mem_insert_of_mem (h ▸ ha2A))
    have hnadj_a1_u2 : ¬ G.Adj a₁ u₂ := by
      intro h
      have : u₂ ∈ NR a₁ := mem_filter.mpr ⟨hu2R, h⟩
      rw [hNR1, mem_singleton] at this
      exact hu12_ne this.symm
    have hnadj_a2_u1 : ¬ G.Adj a₂ u₁ := by
      intro h
      have : u₁ ∈ NR a₂ := mem_filter.mpr ⟨hu1R, h⟩
      rw [hNR2, mem_singleton] at this
      exact hu12_ne this
    let idxOf (x : V) : ℕ :=
      if x = v₀ then 0 else if x = a₁ then 1 else if x = u₁ then 2 else if x = u₂ then 3 else 4
    have hidx0 : idxOf v₀ = 0 := by simp [idxOf]
    have hidx1 : idxOf a₁ = 1 := by simp [idxOf, hv0_ne_a1.symm]
    have hidx2 : idxOf u₁ = 2 := by simp [idxOf, hv0_ne_u1.symm, ha1_ne_u1.symm]
    have hidx3 : idxOf u₂ = 3 := by simp [idxOf, hv0_ne_u2.symm, ha1_ne_u2.symm, hu12_ne.symm]
    have hidx4 : idxOf a₂ = 4 := by
      simp [idxOf, hv0_ne_a2.symm, ha12_ne.symm, ha2_ne_u1, ha2_ne_u2]
    have hcases (x : V) : x = v₀ ∨ x = a₁ ∨ x = a₂ ∨ x = u₁ ∨ x = u₂ := by
      rcases hpart_univ x with rfl | hxA | hxR
      · exact Or.inl rfl
      · rw [hA_pair] at hxA
        rcases mem_insert.mp hxA with rfl | hx2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (mem_singleton.mp hx2)))
      · rw [hR_eq] at hxR
        rcases mem_insert.mp hxR with rfl | hx2
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton.mp hx2))))
    refine ⟨fun x k => c5Vec (idxOf x) k, ?_⟩
    intro x y hxy k₁ k₂ hk₁ hk₂
    have hedge : (idxOf x, idxOf y) ∈
        ([(0, 1), (1, 0), (0, 4), (4, 0), (1, 2), (2, 1),
          (2, 3), (3, 2), (3, 4), (4, 3)] : List (ℕ × ℕ)) := by
      rcases hcases x with hx | hx | hx | hx | hx <;>
        rcases hcases y with hy | hy | hy | hy | hy <;>
        rw [hx, hy] at hxy ⊢
      · exact (hxy.ne rfl).elim
      · rw [hidx0, hidx1]; simp
      · rw [hidx0, hidx4]; simp
      · exact ((hR_not_v₀ u₁ hu1R).2 hxy).elim
      · exact ((hR_not_v₀ u₂ hu2R).2 hxy).elim
      · rw [hidx1, hidx0]; simp
      · exact (hxy.ne rfl).elim
      · exact (hA_indep a₁ ha1A a₂ ha2A hxy).elim
      · rw [hidx1, hidx2]; simp
      · exact (hnadj_a1_u2 hxy).elim
      · rw [hidx4, hidx0]; simp
      · exact (hA_indep a₂ ha2A a₁ ha1A hxy).elim
      · exact (hxy.ne rfl).elim
      · exact (hnadj_a2_u1 hxy).elim
      · rw [hidx4, hidx3]; simp
      · exact ((hR_not_v₀ u₁ hu1R).2 hxy.symm).elim
      · rw [hidx2, hidx1]; simp
      · exact (hnadj_a2_u1 hxy.symm).elim
      · exact (hxy.ne rfl).elim
      · rw [hidx2, hidx3]; simp
      · exact ((hR_not_v₀ u₂ hu2R).2 hxy.symm).elim
      · exact (hnadj_a1_u2 hxy.symm).elim
      · rw [hidx3, hidx4]; simp
      · rw [hidx3, hidx2]; simp
      · exact (hxy.ne rfl).elim
    exact c5_edge_ok (idxOf x, idxOf y) hedge k₁ k₂ hk₁ hk₂
  have hd3 : 3 ≤ d := by
    by_contra hlt3
    have hd_eq2 : d = 2 := by omega
    have hmoore : r ≤ 2 := by simpa [hd_eq2] using moore
    omega
  have hr_is3 : R.card = 3 := by change r = 3; omega
  have hd_is3 : A.card = 3 := by change d = 3; omega
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hR_eq⟩ := card_eq_three.mp hr_is3
  have hu1R : u₁ ∈ R := by rw [hR_eq]; simp
  have hu2R : u₂ ∈ R := by rw [hR_eq]; simp
  have hu3R : u₃ ∈ R := by rw [hR_eq]; simp
  have hNR_six : ∀ a ∈ A,
      NR a = {u₁} ∨ NR a = {u₂} ∨ NR a = {u₃} ∨
      NR a = {u₁, u₂} ∨ NR a = {u₁, u₃} ∨ NR a = {u₂, u₃} := by
    intro a ha
    have hsub : NR a ⊆ {u₁, u₂, u₃} := hR_eq ▸ filter_subset _ R
    have hle2 : (NR a).card ≤ 2 := by have := card_NR_le a ha; omega
    have hne0 : (NR a).Nonempty := nonempty_NR a ha
    by_cases h1 : u₁ ∈ NR a <;> by_cases h2 : u₂ ∈ NR a <;> by_cases h3 : u₃ ∈ NR a
    · exfalso
      have hall : ({u₁, u₂, u₃} : Finset V) ⊆ NR a :=
        insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h3))
      have hc := (hR_eq ▸ card_le_card hall : R.card ≤ (NR a).card)
      omega
    · right; right; right; left
      refine Subset.antisymm (fun z hz => ?_) (insert_subset h1 (singleton_subset_iff.mpr h2))
      rcases mem_insert.mp (hsub hz) with rfl | hz'
      · simp
      · rcases mem_insert.mp hz' with rfl | hz3
        · simp
        · exact (h3 (mem_singleton.mp hz3 ▸ hz)).elim
    · right; right; right; right; left
      refine Subset.antisymm (fun z hz => ?_) (insert_subset h1 (singleton_subset_iff.mpr h3))
      rcases mem_insert.mp (hsub hz) with rfl | hz'
      · simp
      · rcases mem_insert.mp hz' with rfl | hz3
        · exact (h2 hz).elim
        · simp [mem_singleton.mp hz3]
    · left
      refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.mpr h1)
      rcases mem_insert.mp (hsub hz) with rfl | hz'
      · simp
      · rcases mem_insert.mp hz' with rfl | hz3
        · exact (h2 hz).elim
        · exact (h3 (mem_singleton.mp hz3 ▸ hz)).elim
    · right; right; right; right; right
      refine Subset.antisymm (fun z hz => ?_) (insert_subset h2 (singleton_subset_iff.mpr h3))
      rcases mem_insert.mp (hsub hz) with rfl | hz'
      · exact (h1 hz).elim
      · exact hz'
    · right; left
      refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.mpr h2)
      rcases mem_insert.mp (hsub hz) with rfl | hz'
      · exact (h1 hz).elim
      · rcases mem_insert.mp hz' with rfl | hz3
        · simp
        · exact (h3 (mem_singleton.mp hz3 ▸ hz)).elim
    · right; right; left
      refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.mpr h3)
      rcases mem_insert.mp (hsub hz) with rfl | hz'
      · exact (h1 hz).elim
      · rcases mem_insert.mp hz' with rfl | hz3
        · exact (h2 hz).elim
        · exact hz3
    · exfalso
      obtain ⟨w, hw⟩ := hne0
      rcases mem_insert.mp (hsub hw) with rfl | hw'
      · exact h1 hw
      · rcases mem_insert.mp hw' with rfl | hw3
        · exact h2 hw
        · exact h3 (mem_singleton.mp hw3 ▸ hw)
  have not_single (a : V) (ha : a ∈ A) (x y : V) (hyR : y ∈ R) (hyx : y ≠ x)
      (hn : ¬ G.Adj y x) (hS : NR a = {x}) : False := by
    have hny : y ∉ NR a := by rw [hS, mem_singleton]; exact hyx
    obtain ⟨w, hw, hyw⟩ := dom_NR a ha y hyR hny
    rw [hS, mem_singleton] at hw
    exact hn (hw ▸ hyw)
  have not_pair_adj (a : V) (ha : a ∈ A) (x y : V) (hxy : G.Adj x y) (hS : NR a = {x, y}) : False :=
    indep_NR a ha x (by rw [hS]; simp) y (by rw [hS]; simp) hxy
  have not_pair_iso (a : V) (ha : a ∈ A) (x y z : V) (hzR : z ∈ R) (hzx : z ≠ x) (hzy : z ≠ y)
      (hnx : ¬ G.Adj z x) (hny : ¬ G.Adj z y) (hS : NR a = {x, y}) : False := by
    have hnz : z ∉ NR a := by simp [hS, hzx, hzy]
    obtain ⟨w, hw, hzw⟩ := dom_NR a ha z hzR hnz
    rw [hS] at hw
    rcases mem_insert.mp hw with rfl | hwy
    · exact hnx hzw
    · exact hny (mem_singleton.mp hwy ▸ hzw)
  have hex_valid : ∃ Valid : Finset (Finset V), Valid.card ≤ 2 ∧ ∀ a ∈ A, NR a ∈ Valid := by
    by_cases e12 : G.Adj u₁ u₂ <;> by_cases e13 : G.Adj u₁ u₃ <;> by_cases e23 : G.Adj u₂ u₃
    · exact (not_adj_of_cf3 hmax.1 e12 e13 e23).elim
    · refine ⟨{{u₁}, {u₂, u₃}}, card_insert_le _ _, fun a ha => ?_⟩
      rcases hNR_six a ha with h | h | h | h | h | h
      · simp [h]
      · exact (not_single a ha u₂ u₃ hu3R hu23.symm (fun h' => e23 h'.symm) h).elim
      · exact (not_single a ha u₃ u₂ hu2R hu23 e23 h).elim
      · exact (not_pair_adj a ha u₁ u₂ e12 h).elim
      · exact (not_pair_adj a ha u₁ u₃ e13 h).elim
      · simp [h]
    · refine ⟨{{u₂}, {u₁, u₃}}, card_insert_le _ _, fun a ha => ?_⟩
      rcases hNR_six a ha with h | h | h | h | h | h
      · exact (not_single a ha u₁ u₃ hu3R hu13.symm (fun h' => e13 h'.symm) h).elim
      · simp [h]
      · exact (not_single a ha u₃ u₁ hu1R hu13 e13 h).elim
      · exact (not_pair_adj a ha u₁ u₂ e12 h).elim
      · simp [h]
      · exact (not_pair_adj a ha u₂ u₃ e23 h).elim
    · refine ⟨{{u₁, u₃}, {u₂, u₃}}, card_insert_le _ _, fun a ha => ?_⟩
      rcases hNR_six a ha with h | h | h | h | h | h
      · exact (not_single a ha u₁ u₃ hu3R hu13.symm (fun h' => e13 h'.symm) h).elim
      · exact (not_single a ha u₂ u₃ hu3R hu23.symm (fun h' => e23 h'.symm) h).elim
      · exact (not_single a ha u₃ u₁ hu1R hu13 e13 h).elim
      · exact (not_pair_adj a ha u₁ u₂ e12 h).elim
      · simp [h]
      · simp [h]
    · refine ⟨{{u₃}, {u₁, u₂}}, card_insert_le _ _, fun a ha => ?_⟩
      rcases hNR_six a ha with h | h | h | h | h | h
      · exact (not_single a ha u₁ u₂ hu2R hu12.symm (fun h' => e12 h'.symm) h).elim
      · exact (not_single a ha u₂ u₁ hu1R hu12 e12 h).elim
      · simp [h]
      · simp [h]
      · exact (not_pair_adj a ha u₁ u₃ e13 h).elim
      · exact (not_pair_adj a ha u₂ u₃ e23 h).elim
    · refine ⟨{{u₁, u₂}, {u₂, u₃}}, card_insert_le _ _, fun a ha => ?_⟩
      rcases hNR_six a ha with h | h | h | h | h | h
      · exact (not_single a ha u₁ u₂ hu2R hu12.symm (fun h' => e12 h'.symm) h).elim
      · exact (not_single a ha u₂ u₁ hu1R hu12 e12 h).elim
      · exact (not_single a ha u₃ u₂ hu2R hu23 e23 h).elim
      · simp [h]
      · exact (not_pair_adj a ha u₁ u₃ e13 h).elim
      · simp [h]
    · refine ⟨{{u₁, u₂}, {u₁, u₃}}, card_insert_le _ _, fun a ha => ?_⟩
      rcases hNR_six a ha with h | h | h | h | h | h
      · exact (not_single a ha u₁ u₂ hu2R hu12.symm (fun h' => e12 h'.symm) h).elim
      · exact (not_single a ha u₂ u₁ hu1R hu12 e12 h).elim
      · exact (not_single a ha u₃ u₁ hu1R hu13 e13 h).elim
      · simp [h]
      · simp [h]
      · exact (not_pair_adj a ha u₂ u₃ e23 h).elim
    · refine ⟨∅, by simp, fun a ha => ?_⟩
      rcases hNR_six a ha with h | h | h | h | h | h
      · exact (not_single a ha u₁ u₂ hu2R hu12.symm (fun h' => e12 h'.symm) h).elim
      · exact (not_single a ha u₂ u₁ hu1R hu12 e12 h).elim
      · exact (not_single a ha u₃ u₁ hu1R hu13 e13 h).elim
      · exact (not_pair_iso a ha u₁ u₂ u₃ hu3R hu13.symm hu23.symm
          (fun h' => e13 h'.symm) (fun h' => e23 h'.symm) h).elim
      · exact (not_pair_iso a ha u₁ u₃ u₂ hu2R hu12.symm hu23
          (fun h' => e12 h'.symm) e23 h).elim
      · exact (not_pair_iso a ha u₂ u₃ u₁ hu1R hu12 hu13 e12 e13 h).elim
  obtain ⟨Valid, hVcard, hVmem⟩ := hex_valid
  have himg_sub : A.image NR ⊆ Valid := by
    intro S hS
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hS
    exact hVmem a ha
  have hinjOn : Set.InjOn NR (A : Set V) := fun a₁ ha₁ a₂ ha₂ h => inj_NR a₁ ha₁ a₂ ha₂ h
  have h3_le_2 : 3 ≤ 2 := by
    calc 3 = A.card := hd_is3.symm
      _ = (A.image NR).card := (card_image_of_injOn hinjOn).symm
      _ ≤ Valid.card := card_le_card himg_sub
      _ ≤ 2 := hVcard
  omega

end OMA.P_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1.H1 := by
  intro V inst G hcard hmax hinj
  exact OMA.P_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1_H2_R1_H1.clebsch_of_le_seven V G hcard hmax hinj
