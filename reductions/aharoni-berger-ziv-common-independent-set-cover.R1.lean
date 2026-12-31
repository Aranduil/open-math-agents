import OMAStatements.S_aharoni_berger_ziv_common_independent_set_cover

-- Reduction aharoni-berger-ziv-common-independent-set-cover.R1 of Aharoni–Berger–Ziv conjecture: covering a ground set by k+1 common independent sets of two matroids
-- Credit: @para1lel
-- Normalizes to Fin n with full ground sets, disjoint partitions, no common coloops, and proves k = 1 and n <= 2*k + 1 directly.
-- Splits the remaining core into H1 (settled k = 2 case) and H2 (open k >= 3 case).

namespace OMA.R_aharoni_berger_ziv_common_independent_set_cover_R1

def H1 : Prop :=
  ∀ (n : ℕ) (M₁ M₂ : Matroid (Fin n)),
    6 ≤ n → M₁.E = Set.univ → M₂.E = Set.univ →
    (∀ x, ¬ (M₁.IsColoop x ∧ M₂.IsColoop x)) →
    (∃ I : Fin 2 → Set (Fin n),
      (∀ j, M₁.Indep (I j)) ∧ Pairwise (Function.onFun Disjoint I) ∧ (⋃ j, I j) = Set.univ) →
    (∃ I : Fin 2 → Set (Fin n),
      (∀ j, M₂.Indep (I j)) ∧ Pairwise (Function.onFun Disjoint I) ∧ (⋃ j, I j) = Set.univ) →
    ∃ S : Fin 3 → Set (Fin n),
      (∀ j, M₁.Indep (S j) ∧ M₂.Indep (S j)) ∧ (⋃ j, S j) = Set.univ

def H2 : Prop :=
  ∀ (k n : ℕ) (M₁ M₂ : Matroid (Fin n)),
    3 ≤ k → 2 * k + 2 ≤ n → M₁.E = Set.univ → M₂.E = Set.univ →
    (∀ x, ¬ (M₁.IsColoop x ∧ M₂.IsColoop x)) →
    (∃ I : Fin k → Set (Fin n),
      (∀ j, M₁.Indep (I j)) ∧ Pairwise (Function.onFun Disjoint I) ∧ (⋃ j, I j) = Set.univ) →
    (∃ I : Fin k → Set (Fin n),
      (∀ j, M₂.Indep (I j)) ∧ Pairwise (Function.onFun Disjoint I) ∧ (⋃ j, I j) = Set.univ) →
    ∃ S : Fin (k + 1) → Set (Fin n),
      (∀ j, M₁.Indep (S j) ∧ M₂.Indep (S j)) ∧ (⋃ j, S j) = Set.univ

section Helpers

private lemma fiber_two_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : α → β) {s : Finset α} {m : ℕ} {x₁ x₂ : β}
    (hs : s.card ≤ 2 * m) (hne : x₁ ≠ x₂)
    (h1 : (s.filter (fun e => u e = x₁)).card = m)
    (h2 : (s.filter (fun e => u e = x₂)).card = m)
    {e : α} (he : e ∈ s) : u e = x₁ ∨ u e = x₂ := by
  have hdisj : Disjoint (s.filter (fun z => u z = x₁)) (s.filter (fun z => u z = x₂)) := by
    rw [Finset.disjoint_filter]
    intro z _ hz1 hz2
    exact hne (hz1.symm.trans hz2)
  have hsub : s.filter (fun z => u z = x₁) ∪ s.filter (fun z => u z = x₂) ⊆ s :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard : (s.filter (fun z => u z = x₁) ∪ s.filter (fun z => u z = x₂)).card = 2 * m := by
    rw [Finset.card_union_of_disjoint hdisj, h1, h2]
    omega
  have heq : s.filter (fun z => u z = x₁) ∪ s.filter (fun z => u z = x₂) = s :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : e ∈ s.filter (fun z => u z = x₁) ∪ s.filter (fun z => u z = x₂) := by
    rwa [heq]
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hmem
  exact hmem.imp And.right And.right

private lemma exists_pair_of_two_heavy {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (u : α → β) (v : α → γ) {s : Finset α} {k : ℕ} {x₁ x₂ : β}
    (hs : s.card ≤ 2 * (k + 1))
    (hv : ∀ y, (s.filter (fun e => v e = y)).card ≤ k + 1)
    (hne : x₁ ≠ x₂)
    (h1 : (s.filter (fun e => u e = x₁)).card = k + 1)
    (h2 : (s.filter (fun e => u e = x₂)).card = k + 1) :
    ∃ a ∈ s, ∃ b ∈ s, u a ≠ u b ∧ v a ≠ v b ∧
      (∀ x, (s.filter (fun e => u e = x)).card = k + 1 → u a = x ∨ u b = x) ∧
      (∀ y, (s.filter (fun e => v e = y)).card = k + 1 → v a = y ∨ v b = y) := by
  have hall : ∀ e ∈ s, u e = x₁ ∨ u e = x₂ := fun e he => fiber_two_cover u hs hne h1 h2 he
  have hU_only : ∀ x, (s.filter (fun e => u e = x)).card = k + 1 → x = x₁ ∨ x = x₂ := by
    intro x hx
    have hpos : (s.filter (fun e => u e = x)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hpos
    rw [Finset.mem_filter] at he
    rcases hall e he.1 with h | h <;> [left; right] <;> exact he.2.symm.trans h
  by_cases hV : ∃ y₁, (s.filter (fun e => v e = y₁)).card = k + 1
  · obtain ⟨y₁, hy₁⟩ := hV
    have hVy₁ : (s.filter (fun e => v e = y₁)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hVy₁
    rw [Finset.mem_filter] at ha
    have hother : ∃ x', (s.filter (fun e => u e = x')).card = k + 1 ∧ x' ≠ u a ∧
        (∀ x, x = x₁ ∨ x = x₂ → u a = x ∨ x' = x) := by
      rcases hall a ha.1 with hua | hua
      · exact ⟨x₂, h2, by rw [hua]; exact hne.symm, fun x hx => by rcases hx with rfl | rfl <;> simp [hua]⟩
      · exact ⟨x₁, h1, by rw [hua]; exact hne, fun x hx => by rcases hx with rfl | rfl <;> simp [hua]⟩
    obtain ⟨x', hx', hx'ne, hxcov⟩ := hother
    have hnot_sub : ¬ s.filter (fun e => u e = x') ⊆ s.filter (fun e => v e = y₁) := by
      intro hsub
      have ha_not : a ∉ s.filter (fun e => u e = x') := by
        simp [Finset.mem_filter, hx'ne.symm]
      have hins : insert a (s.filter (fun e => u e = x')) ⊆ s.filter (fun e => v e = y₁) := by
        rw [Finset.insert_subset_iff]
        exact ⟨Finset.mem_filter.mpr ha, hsub⟩
      have hle := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem ha_not, hx', hy₁] at hle
      omega
    obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp hnot_sub
    rw [Finset.mem_filter] at hb1 hb2
    have hvb : v b ≠ y₁ := fun h => hb2 ⟨hb1.1, h⟩
    refine ⟨a, ha.1, b, hb1.1, ?_, ?_, ?_, ?_⟩
    · rw [hb1.2]; exact hx'ne.symm
    · rw [ha.2]; exact hvb.symm
    · intro x hx
      rw [hb1.2]
      exact hxcov x (hU_only x hx)
    · intro y hy
      by_cases hyy : y = y₁
      · left; exact ha.2.trans hyy.symm
      · right
        rcases fiber_two_cover v hs (Ne.symm hyy) hy₁ hy hb1.1 with h | h
        · exact absurd h hvb
        · exact h
  · push Not at hV
    have hF1 : (s.filter (fun e => u e = x₁)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hF1
    rw [Finset.mem_filter] at ha
    have hva_lt : (s.filter (fun e => v e = v a)).card < k + 1 :=
      Nat.lt_of_le_of_ne (hv (v a)) (hV (v a))
    have hnot_sub : ¬ s.filter (fun e => u e = x₂) ⊆ s.filter (fun e => v e = v a) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp hnot_sub
    rw [Finset.mem_filter] at hb1 hb2
    have hvb : v b ≠ v a := fun h => hb2 ⟨hb1.1, h⟩
    refine ⟨a, ha.1, b, hb1.1, ?_, hvb.symm, ?_, ?_⟩
    · rw [ha.2, hb1.2]; exact hne
    · intro x hx
      rcases hU_only x hx with rfl | rfl
      · left; exact ha.2
      · right; exact hb1.2
    · intro y hy
      exact absurd hy (hV y)

private lemma exists_good_pair {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (u : α → β) (v : α → γ) {s : Finset α} {k : ℕ}
    (hs_gt : k + 1 < s.card) (hs_le : s.card ≤ 2 * (k + 1))
    (hu : ∀ x, (s.filter (fun e => u e = x)).card ≤ k + 1)
    (hv : ∀ y, (s.filter (fun e => v e = y)).card ≤ k + 1)
    (hneed : (∃ x, (s.filter (fun e => u e = x)).card = k + 1) ∨
             (∃ y, (s.filter (fun e => v e = y)).card = k + 1) ∨
             2 * k < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, u a ≠ u b ∧ v a ≠ v b ∧
      (∀ x, (s.filter (fun e => u e = x)).card = k + 1 → u a = x ∨ u b = x) ∧
      (∀ y, (s.filter (fun e => v e = y)).card = k + 1 → v a = y ∨ v b = y) := by
  by_cases hU2 : ∃ x₁ x₂, x₁ ≠ x₂ ∧
      (s.filter (fun e => u e = x₁)).card = k + 1 ∧
      (s.filter (fun e => u e = x₂)).card = k + 1
  · obtain ⟨x₁, x₂, hne, h1, h2⟩ := hU2
    exact exists_pair_of_two_heavy u v hs_le hv hne h1 h2
  by_cases hV2 : ∃ y₁ y₂, y₁ ≠ y₂ ∧
      (s.filter (fun e => v e = y₁)).card = k + 1 ∧
      (s.filter (fun e => v e = y₂)).card = k + 1
  · obtain ⟨y₁, y₂, hne, h1, h2⟩ := hV2
    obtain ⟨a, ha, b, hb, hva, hua, hvcov, hucov⟩ :=
      exists_pair_of_two_heavy v u hs_le hu hne h1 h2
    exact ⟨a, ha, b, hb, hua, hva, hucov, hvcov⟩
  push Not at hU2 hV2
  by_cases hU1 : ∃ x₁, (s.filter (fun e => u e = x₁)).card = k + 1
  · obtain ⟨x₁, hx₁⟩ := hU1
    have hU_uniq : ∀ x, (s.filter (fun e => u e = x)).card = k + 1 → x = x₁ := by
      intro x hx
      by_contra hne
      exact hU2 x x₁ hne hx hx₁
    by_cases hV1 : ∃ y₁, (s.filter (fun e => v e = y₁)).card = k + 1
    · obtain ⟨y₁, hy₁⟩ := hV1
      have hV_uniq : ∀ y, (s.filter (fun e => v e = y)).card = k + 1 → y = y₁ := by
        intro y hy
        by_contra hne
        exact hV2 y y₁ hne hy hy₁
      by_cases hdiff : ∃ a ∈ s, u a = x₁ ∧ v a ≠ y₁
      · obtain ⟨a, ha, hua, hva⟩ := hdiff
        have hnot_sub : ¬ s.filter (fun e => v e = y₁) ⊆ s.filter (fun e => u e = x₁) := by
          intro hsub
          have ha_not : a ∉ s.filter (fun e => v e = y₁) := by
            simp [Finset.mem_filter, hva]
          have hins : insert a (s.filter (fun e => v e = y₁)) ⊆ s.filter (fun e => u e = x₁) := by
            rw [Finset.insert_subset_iff]
            exact ⟨Finset.mem_filter.mpr ⟨ha, hua⟩, hsub⟩
          have hle := Finset.card_le_card hins
          rw [Finset.card_insert_of_notMem ha_not, hy₁, hx₁] at hle
          omega
        obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp hnot_sub
        rw [Finset.mem_filter] at hb1 hb2
        have hub : u b ≠ x₁ := fun h => hb2 ⟨hb1.1, h⟩
        refine ⟨a, ha, b, hb1.1, ?_, ?_, ?_, ?_⟩
        · rw [hua]; exact hub.symm
        · rw [hb1.2]; exact hva
        · intro x hx; left; rw [hua, hU_uniq x hx]
        · intro y hy; right; rw [hb1.2, hV_uniq y hy]
      · push Not at hdiff
        have hsub : s.filter (fun e => u e = x₁) ⊆ s.filter (fun e => v e = y₁) := by
          intro e he
          rw [Finset.mem_filter] at he ⊢
          exact ⟨he.1, hdiff e he.1 he.2⟩
        have heq : s.filter (fun e => u e = x₁) = s.filter (fun e => v e = y₁) :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (s.filter (fun e => u e = x₁)).card)
        rw [Finset.mem_filter] at ha
        have hnot_all : ¬ s ⊆ s.filter (fun e => u e = x₁) := by
          intro hs_sub
          have hle := Finset.card_le_card hs_sub
          omega
        obtain ⟨b, hb, hbnot⟩ := Finset.not_subset.mp hnot_all
        have hub : u b ≠ x₁ := fun h => hbnot (Finset.mem_filter.mpr ⟨hb, h⟩)
        have hvb : v b ≠ y₁ := by
          intro h
          have : b ∈ s.filter (fun e => v e = y₁) := Finset.mem_filter.mpr ⟨hb, h⟩
          rw [← heq] at this
          exact hbnot this
        have hva : v a = y₁ := hdiff a ha.1 ha.2
        refine ⟨a, ha.1, b, hb, ?_, ?_, ?_, ?_⟩
        · rw [ha.2]; exact hub.symm
        · rw [hva]; exact hvb.symm
        · intro x hx; left; rw [ha.2, hU_uniq x hx]
        · intro y hy; left; rw [hva, hV_uniq y hy]
    · push Not at hV1
      have hnot_all : ¬ s ⊆ s.filter (fun e => u e = x₁) := by
        intro hs_sub
        have hle := Finset.card_le_card hs_sub
        omega
      obtain ⟨b, hb, hbnot⟩ := Finset.not_subset.mp hnot_all
      have hub : u b ≠ x₁ := fun h => hbnot (Finset.mem_filter.mpr ⟨hb, h⟩)
      have hvb_lt : (s.filter (fun e => v e = v b)).card < k + 1 :=
        Nat.lt_of_le_of_ne (hv (v b)) (hV1 (v b))
      have hnot_sub : ¬ s.filter (fun e => u e = x₁) ⊆ s.filter (fun e => v e = v b) := by
        intro hsub
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨a, ha1, ha2⟩ := Finset.not_subset.mp hnot_sub
      rw [Finset.mem_filter] at ha1 ha2
      have hva : v a ≠ v b := fun h => ha2 ⟨ha1.1, h⟩
      refine ⟨a, ha1.1, b, hb, ?_, hva, ?_, ?_⟩
      · rw [ha1.2]; exact hub.symm
      · intro x hx; left; rw [ha1.2, hU_uniq x hx]
      · intro y hy; exact absurd hy (hV1 y)
  · push Not at hU1
    by_cases hV1 : ∃ y₁, (s.filter (fun e => v e = y₁)).card = k + 1
    · obtain ⟨y₁, hy₁⟩ := hV1
      have hV_uniq : ∀ y, (s.filter (fun e => v e = y)).card = k + 1 → y = y₁ := by
        intro y hy
        by_contra hne
        exact hV2 y y₁ hne hy hy₁
      have hnot_all : ¬ s ⊆ s.filter (fun e => v e = y₁) := by
        intro hs_sub
        have hle := Finset.card_le_card hs_sub
        omega
      obtain ⟨b, hb, hbnot⟩ := Finset.not_subset.mp hnot_all
      have hvb : v b ≠ y₁ := fun h => hbnot (Finset.mem_filter.mpr ⟨hb, h⟩)
      have hub_lt : (s.filter (fun e => u e = u b)).card < k + 1 :=
        Nat.lt_of_le_of_ne (hu (u b)) (hU1 (u b))
      have hnot_sub : ¬ s.filter (fun e => v e = y₁) ⊆ s.filter (fun e => u e = u b) := by
        intro hsub
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨a, ha1, ha2⟩ := Finset.not_subset.mp hnot_sub
      rw [Finset.mem_filter] at ha1 ha2
      have hua : u a ≠ u b := fun h => ha2 ⟨ha1.1, h⟩
      refine ⟨a, ha1.1, b, hb, hua, ?_, ?_, ?_⟩
      · rw [ha1.2]; exact hvb.symm
      · intro x hx; exact absurd hx (hU1 x)
      · intro y hy; left; rw [ha1.2, hV_uniq y hy]
    · push Not at hV1
      have hbig : 2 * k < s.card := by
        rcases hneed with ⟨x, hx⟩ | ⟨y, hy⟩ | hbig
        · exact absurd hx (hU1 x)
        · exact absurd hy (hV1 y)
        · exact hbig
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      have hu_le : (s.filter (fun e => u e = u a)).card ≤ k :=
        Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (hu (u a)) (hU1 (u a)))
      have hv_le : (s.filter (fun e => v e = v a)).card ≤ k :=
        Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (hv (v a)) (hV1 (v a)))
      have hbad_le : (s.filter (fun e => u e = u a) ∪ s.filter (fun e => v e = v a)).card ≤ 2 * k := by
        calc (s.filter (fun e => u e = u a) ∪ s.filter (fun e => v e = v a)).card
            ≤ (s.filter (fun e => u e = u a)).card + (s.filter (fun e => v e = v a)).card :=
              Finset.card_union_le _ _
          _ ≤ k + k := Nat.add_le_add hu_le hv_le
          _ = 2 * k := by omega
      have hnot_sub : ¬ s ⊆ s.filter (fun e => u e = u a) ∪ s.filter (fun e => v e = v a) := by
        intro hsub
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨b, hb, hbnot⟩ := Finset.not_subset.mp hnot_sub
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hbnot
      have hub : u a ≠ u b := fun h => hbnot (Or.inl ⟨hb, h.symm⟩)
      have hvb : v a ≠ v b := fun h => hbnot (Or.inr ⟨hb, h.symm⟩)
      exact ⟨a, ha, b, hb, hub, hvb, fun x hx => absurd hx (hU1 x), fun y hy => absurd hy (hV1 y)⟩

private lemma bipartite_pair_cover {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (u : α → β) (v : α → γ) :
    ∀ (k : ℕ) (s : Finset α),
      s.card ≤ 2 * k →
      (∀ x, (s.filter (fun e => u e = x)).card ≤ k) →
      (∀ y, (s.filter (fun e => v e = y)).card ≤ k) →
      ∃ f : Fin k → Finset α,
        (∀ j, (f j).card ≤ 2 ∧ ∀ x ∈ f j, ∀ y ∈ f j, x ≠ y → u x ≠ u y ∧ v x ≠ v y) ∧
        (∀ j, f j ⊆ s) ∧
        (∀ e ∈ s, ∃ j, e ∈ f j) := by
  intro k
  induction k with
  | zero =>
    intro s hs _ _
    have hempty : s = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    intro e he
    rw [hempty] at he
    exact absurd he (Finset.notMem_empty e)
  | succ k ih =>
    intro s hs hu hv
    by_cases hsmall : s.card ≤ k + 1
    · let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
      let f : Fin (k + 1) → Finset α := fun j =>
        if hj : j.val < s.card then {(e.symm ⟨j.val, hj⟩).val} else ∅
      refine ⟨f, ?_, ?_, ?_⟩
      · intro j
        dsimp only [f]
        split_ifs with hj
        · exact ⟨by simp, fun x hx y hy hne => by
            simp only [Finset.mem_singleton] at hx hy
            exact absurd (hx.trans hy.symm) hne⟩
        · exact ⟨by simp, fun x hx => absurd hx (Finset.notMem_empty x)⟩
      · intro j
        dsimp only [f]
        split_ifs with hj
        · exact Finset.singleton_subset_iff.mpr (e.symm ⟨j.val, hj⟩).property
        · exact Finset.empty_subset _
      · intro x hx
        let j : Fin (k + 1) := ⟨(e ⟨x, hx⟩).val, lt_of_lt_of_le (e ⟨x, hx⟩).isLt hsmall⟩
        refine ⟨j, ?_⟩
        dsimp only [f, j]
        rw [dif_pos (e ⟨x, hx⟩).isLt]
        simp
    · push Not at hsmall
      by_cases hneed : (∃ x, (s.filter (fun e => u e = x)).card = k + 1) ∨
          (∃ y, (s.filter (fun e => v e = y)).card = k + 1) ∨
          2 * k < s.card
      · obtain ⟨a, ha, b, hb, hua, hva, hucov, hvcov⟩ :=
          exists_good_pair u v hsmall hs hu hv hneed
        have hab : a ≠ b := fun h => hua (by rw [h])
        let s' : Finset α := (s.erase a).erase b
        have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
        have hs'_card : s'.card ≤ 2 * k := by
          have h1 : s'.card = (s.erase a).card - 1 := Finset.card_erase_of_mem hb'
          have h2 : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem ha
          omega
        have hu' : ∀ x, (s'.filter (fun e => u e = x)).card ≤ k := by
          intro x
          have hsub : s'.filter (fun e => u e = x) ⊆ s.filter (fun e => u e = x) := by
            intro e he
            rw [Finset.mem_filter] at he ⊢
            exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he.1), he.2⟩
          by_cases hxeq : (s.filter (fun e => u e = x)).card = k + 1
          · rcases hucov x hxeq with hax | hbx
            · have ha_mem : a ∈ s.filter (fun e => u e = x) := Finset.mem_filter.mpr ⟨ha, hax⟩
              have ha_not : a ∉ s'.filter (fun e => u e = x) := by
                simp [s', Finset.mem_filter, Finset.mem_erase]
              have hlt : (s'.filter (fun e => u e = x)).card < (s.filter (fun e => u e = x)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ha_not (heq ▸ ha_mem)⟩)
              omega
            · have hb_mem : b ∈ s.filter (fun e => u e = x) := Finset.mem_filter.mpr ⟨hb, hbx⟩
              have hb_not : b ∉ s'.filter (fun e => u e = x) := by
                simp [s', Finset.mem_filter, Finset.mem_erase]
              have hlt : (s'.filter (fun e => u e = x)).card < (s.filter (fun e => u e = x)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hb_not (heq ▸ hb_mem)⟩)
              omega
          · have hle := Finset.card_le_card hsub
            have hxk := hu x
            omega
        have hv' : ∀ y, (s'.filter (fun e => v e = y)).card ≤ k := by
          intro y
          have hsub : s'.filter (fun e => v e = y) ⊆ s.filter (fun e => v e = y) := by
            intro e he
            rw [Finset.mem_filter] at he ⊢
            exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he.1), he.2⟩
          by_cases hyeq : (s.filter (fun e => v e = y)).card = k + 1
          · rcases hvcov y hyeq with hay | hby
            · have ha_mem : a ∈ s.filter (fun e => v e = y) := Finset.mem_filter.mpr ⟨ha, hay⟩
              have ha_not : a ∉ s'.filter (fun e => v e = y) := by
                simp [s', Finset.mem_filter, Finset.mem_erase]
              have hlt : (s'.filter (fun e => v e = y)).card < (s.filter (fun e => v e = y)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ha_not (heq ▸ ha_mem)⟩)
              omega
            · have hb_mem : b ∈ s.filter (fun e => v e = y) := Finset.mem_filter.mpr ⟨hb, hby⟩
              have hb_not : b ∉ s'.filter (fun e => v e = y) := by
                simp [s', Finset.mem_filter, Finset.mem_erase]
              have hlt : (s'.filter (fun e => v e = y)).card < (s.filter (fun e => v e = y)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hb_not (heq ▸ hb_mem)⟩)
              omega
          · have hle := Finset.card_le_card hsub
            have hyk := hv y
            omega
        obtain ⟨f', hf'good, hf'sub, hf'cov⟩ := ih s' hs'_card hu' hv'
        refine ⟨Fin.snoc f' {a, b}, ?_, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · rw [Fin.snoc_last]
            refine ⟨by rw [Finset.card_pair hab], ?_⟩
            intro x hx y hy hne
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact absurd rfl hne
            · exact ⟨hua, hva⟩
            · exact ⟨hua.symm, hva.symm⟩
            · exact absurd rfl hne
          · intro j'
            rw [Fin.snoc_castSucc]
            exact hf'good j'
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · rw [Fin.snoc_last]
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          · intro j'
            rw [Fin.snoc_castSucc]
            exact (hf'sub j').trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        · intro e he
          by_cases hea : e = a
          · exact ⟨Fin.last k, by rw [Fin.snoc_last, hea]; simp⟩
          · by_cases heb : e = b
            · exact ⟨Fin.last k, by rw [Fin.snoc_last, heb]; simp⟩
            · have he' : e ∈ s' :=
                Finset.mem_erase.mpr ⟨heb, Finset.mem_erase.mpr ⟨hea, he⟩⟩
              obtain ⟨j', hj'⟩ := hf'cov e he'
              exact ⟨j'.castSucc, by rw [Fin.snoc_castSucc]; exact hj'⟩
      · push Not at hneed
        obtain ⟨hu_ne, hv_ne, hs_le'⟩ := hneed
        have hu' : ∀ x, (s.filter (fun e => u e = x)).card ≤ k :=
          fun x => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (hu x) (hu_ne x))
        have hv' : ∀ y, (s.filter (fun e => v e = y)).card ≤ k :=
          fun y => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (hv y) (hv_ne y))
        obtain ⟨f', hf'good, hf'sub, hf'cov⟩ := ih s hs_le' hu' hv'
        refine ⟨Fin.snoc f' ∅, ?_, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · rw [Fin.snoc_last]
            exact ⟨by simp, fun x hx => absurd hx (Finset.notMem_empty x)⟩
          · intro j'
            rw [Fin.snoc_castSucc]
            exact hf'good j'
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · rw [Fin.snoc_last]; exact Finset.empty_subset _
          · intro j'
            rw [Fin.snoc_castSucc]; exact hf'sub j'
        · intro e he
          obtain ⟨j', hj'⟩ := hf'cov e he
          exact ⟨j'.castSucc, by rw [Fin.snoc_castSucc]; exact hj'⟩

private lemma indep_of_card_le_two {α : Type*} [DecidableEq α] {M : Matroid α} {s : Finset α}
    (hnl : ∀ x ∈ s, M.IsNonloop x)
    (hpair : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → M.closure {x} ≠ M.closure {y})
    (hcard : s.card ≤ 2) :
    M.Indep (s : Set α) := by
  match h : s.card with
  | 0 =>
    rw [Finset.card_eq_zero.mp h, Finset.coe_empty]
    exact M.empty_indep
  | 1 =>
    obtain ⟨a, hs⟩ := Finset.card_eq_one.mp h
    rw [hs, Finset.coe_singleton]
    exact (hnl a (by rw [hs]; simp)).indep
  | 2 =>
    obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp h
    rw [hs, Finset.coe_pair]
    have ha := hnl a (by rw [hs]; simp)
    have hb := hnl b (by rw [hs]; simp)
    have hcl := hpair a (by rw [hs]; simp) b (by rw [hs]; simp) hab
    have hiff := ha.closure_eq_closure_iff_eq_or_dep hb
    by_contra hdep
    exact hcl (hiff.mpr (Or.inr hdep))
  | _ + 3 => omega

private lemma fiber_card_le_of_cover {n k : ℕ} {M : Matroid (Fin n)}
    {I : Fin k → Set (Fin n)}
    (hI : ∀ j, M.Indep (I j)) (hcov : Set.univ ⊆ ⋃ j, I j)
    (s : Finset (Fin n)) (F : Set (Fin n)) :
    (s.filter (fun x => M.closure {x} = F)).card ≤ k := by
  classical
  have hmem : ∀ x : Fin n, ∃ j : Fin k, x ∈ I j := fun x =>
    Set.mem_iUnion.mp (hcov (Set.mem_univ x))
  let g : Fin n → Fin k := fun x => Classical.choose (hmem x)
  have hg : ∀ x, x ∈ I (g x) := fun x => Classical.choose_spec (hmem x)
  have hnl : ∀ x : Fin n, M.IsNonloop x := fun x =>
    ((hI (g x)).subset (Set.singleton_subset_iff.mpr (hg x))).isNonloop_of_mem (Set.mem_singleton x)
  have hinj : Set.InjOn g (s.filter (fun x => M.closure {x} = F) : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    have hpair : M.Indep {x, y} := by
      refine (hI (g x)).subset ?_
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hzx | hzy
      · rw [hzx]; exact hg x
      · rw [hzy, hxy]; exact hg y
    rcases ((hnl x).closure_eq_closure_iff_eq_or_dep (hnl y)).mp (hx.2.trans hy.2.symm) with h | h
    · exact h
    · exact absurd hpair h
  calc (s.filter (fun x => M.closure {x} = F)).card
      ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
    _ = k := by simp

private lemma cover_small_fin {k n : ℕ} (hn : n ≤ 2 * k + 1)
    (M₁ M₂ : Matroid (Fin n))
    (hI₁ : ∃ I : Fin k → Set (Fin n), (∀ j, M₁.Indep (I j)) ∧ Set.univ ⊆ ⋃ j, I j)
    (hI₂ : ∃ I : Fin k → Set (Fin n), (∀ j, M₂.Indep (I j)) ∧ Set.univ ⊆ ⋃ j, I j) :
    ∃ S : Fin (k + 1) → Set (Fin n),
      (∀ j, M₁.Indep (S j) ∧ M₂.Indep (S j)) ∧ (⋃ j, S j) = Set.univ := by
  classical
  obtain ⟨I₁, hI₁_ind, hI₁_cov⟩ := hI₁
  obtain ⟨I₂, hI₂_ind, hI₂_cov⟩ := hI₂
  have hnl₁ : ∀ x : Fin n, M₁.IsNonloop x := by
    intro x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hI₁_cov (Set.mem_univ x))
    exact ((hI₁_ind j).subset (Set.singleton_subset_iff.mpr hj)).isNonloop_of_mem
      (Set.mem_singleton x)
  have hnl₂ : ∀ x : Fin n, M₂.IsNonloop x := by
    intro x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hI₂_cov (Set.mem_univ x))
    exact ((hI₂_ind j).subset (Set.singleton_subset_iff.mpr hj)).isNonloop_of_mem
      (Set.mem_singleton x)
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun _ => ∅, fun _ => ⟨M₁.empty_indep, M₂.empty_indep⟩, ?_⟩
    ext x
    exact Fin.elim0 x
  · let x₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
    let s : Finset (Fin n) := Finset.univ.erase x₀
    have hs_card : s.card ≤ 2 * k := by
      have : s.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_fin]
      omega
    let u : Fin n → Set (Fin n) := fun x => M₁.closure {x}
    let v : Fin n → Set (Fin n) := fun x => M₂.closure {x}
    have hu : ∀ F, (s.filter (fun x => u x = F)).card ≤ k :=
      fun F => fiber_card_le_of_cover hI₁_ind hI₁_cov s F
    have hv : ∀ F, (s.filter (fun x => v x = F)).card ≤ k :=
      fun F => fiber_card_le_of_cover hI₂_ind hI₂_cov s F
    obtain ⟨f, hfgood, _, hfcov⟩ := bipartite_pair_cover u v k s hs_card hu hv
    refine ⟨Fin.snoc (fun j => (f j : Set (Fin n))) {x₀}, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.snoc_last]
        exact ⟨(hnl₁ x₀).indep, (hnl₂ x₀).indep⟩
      · intro j'
        rw [Fin.snoc_castSucc]
        refine ⟨indep_of_card_le_two (fun x _ => hnl₁ x) (fun x hx y hy hne => ((hfgood j').2 x hx y hy hne).1) (hfgood j').1,
                indep_of_card_le_two (fun x _ => hnl₂ x) (fun x hx y hy hne => ((hfgood j').2 x hx y hy hne).2) (hfgood j').1⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x = x₀
      · exact ⟨Fin.last k, by rw [Fin.snoc_last, hx]; simp⟩
      · have hxs : x ∈ s := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
        obtain ⟨j', hj'⟩ := hfcov x hxs
        exact ⟨j'.castSucc, by rw [Fin.snoc_castSucc]; exact hj'⟩

private lemma disjointify_cover {k n : ℕ} {M : Matroid (Fin n)}
    (hI : ∃ I : Fin k → Set (Fin n), (∀ j, M.Indep (I j)) ∧ Set.univ ⊆ ⋃ j, I j) :
    ∃ J : Fin k → Set (Fin n),
      (∀ j, M.Indep (J j)) ∧ Pairwise (Function.onFun Disjoint J) ∧ (⋃ j, J j) = Set.univ := by
  classical
  obtain ⟨I, hI_ind, hI_cov⟩ := hI
  let J : Fin k → Set (Fin n) := fun j => I j \ ⋃ (i : Fin k) (_ : i < j), I i
  refine ⟨J, ?_, ?_, ?_⟩
  · intro j
    exact (hI_ind j).subset Set.sdiff_subset
  · intro i j hij
    change Disjoint (J i) (J j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hlt, hxi.1⟩⟩)
    · exact hxi.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hgt, hxj.1⟩⟩)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hex : ∃ m : ℕ, ∃ hm : m < k, x ∈ I ⟨m, hm⟩ := by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hI_cov (Set.mem_univ x))
      exact ⟨j.val, j.isLt, hj⟩
    let m₀ := Nat.find hex
    obtain ⟨hm₀, hx₀⟩ := Nat.find_spec hex
    refine ⟨⟨m₀, hm₀⟩, hx₀, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro i hi hxi
    exact Nat.find_min hex hi ⟨i.isLt, hxi⟩

private lemma reduce_fin (h1 : H1) (h2 : H2) :
    ∀ (n k : ℕ), 1 ≤ k →
      ∀ (M₁ M₂ : Matroid (Fin n)), M₁.E = Set.univ → M₂.E = Set.univ →
        (∃ I : Fin k → Set (Fin n), (∀ j, M₁.Indep (I j)) ∧ Set.univ ⊆ ⋃ j, I j) →
        (∃ I : Fin k → Set (Fin n), (∀ j, M₂.Indep (I j)) ∧ Set.univ ⊆ ⋃ j, I j) →
        ∃ S : Fin (k + 1) → Set (Fin n),
          (∀ j, M₁.Indep (S j) ∧ M₂.Indep (S j)) ∧ (⋃ j, S j) = Set.univ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk M₁ M₂ hE₁ hE₂ hI₁ hI₂
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨I₁, hI₁_ind, hI₁_cov⟩ := hI₁
      obtain ⟨I₂, hI₂_ind, hI₂_cov⟩ := hI₂
      have hU₁ : M₁.Indep Set.univ := by
        refine (hI₁_ind 0).subset ?_
        intro x hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hI₁_cov hx)
        rwa [Fin.eq_zero j] at hj
      have hU₂ : M₂.Indep Set.univ := by
        refine (hI₂_ind 0).subset ?_
        intro x hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hI₂_cov hx)
        rwa [Fin.eq_zero j] at hj
      refine ⟨fun j => if j = 0 then Set.univ else ∅, ?_, ?_⟩
      · intro j
        dsimp only
        split_ifs
        · exact ⟨hU₁, hU₂⟩
        · exact ⟨M₁.empty_indep, M₂.empty_indep⟩
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨0, by simp⟩
    by_cases hsmall : n ≤ 2 * k + 1
    · exact cover_small_fin hsmall M₁ M₂ hI₁ hI₂
    by_cases hcol : ∃ x : Fin n, M₁.IsColoop x ∧ M₂.IsColoop x
    · classical
      obtain ⟨x, hx₁, hx₂⟩ := hcol
      have hcard : Fintype.card ({x}ᶜ : Set (Fin n)) = n - 1 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase x) (by simp)]
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
      let e : ({x}ᶜ : Set (Fin n)) ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcard
      let M₁' : Matroid (Fin (n - 1)) := ((M₁.delete {x}).restrictSubtype ({x}ᶜ)).mapEquiv e
      let M₂' : Matroid (Fin (n - 1)) := ((M₂.delete {x}).restrictSubtype ({x}ᶜ)).mapEquiv e
      have hE₁' : M₁'.E = Set.univ := by
        simp [M₁']
      have hE₂' : M₂'.E = Set.univ := by
        simp [M₂']
      have hI₁' : ∃ I : Fin k → Set (Fin (n - 1)), (∀ j, M₁'.Indep (I j)) ∧ Set.univ ⊆ ⋃ j, I j := by
        obtain ⟨I₁, hI₁_ind, hI₁_cov⟩ := hI₁
        refine ⟨fun j => e '' ((↑) ⁻¹' I₁ j), ?_, ?_⟩
        · intro j
          simp only [M₁', Matroid.mapEquiv_indep_iff, Matroid.restrictSubtype_indep_iff,
            Matroid.deleteElem_indep_iff]
          have hsub : (↑) '' (e.symm '' (e '' ((↑) ⁻¹' I₁ j))) ⊆ I₁ j := by
            intro y hy
            rcases hy with ⟨z, hz, rfl⟩
            rw [Equiv.symm_image_image] at hz
            exact hz
          refine ⟨(hI₁_ind j).subset hsub, ?_⟩
          intro hxmem
          rcases hxmem with ⟨z, _, hzx⟩
          exact z.property (by simpa using hzx)
        · intro y _
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hI₁_cov (Set.mem_univ (e.symm y).val))
          exact Set.mem_iUnion.mpr ⟨j, e.symm y, hj, Equiv.apply_symm_apply e y⟩
      have hI₂' : ∃ I : Fin k → Set (Fin (n - 1)), (∀ j, M₂'.Indep (I j)) ∧ Set.univ ⊆ ⋃ j, I j := by
        obtain ⟨I₂, hI₂_ind, hI₂_cov⟩ := hI₂
        refine ⟨fun j => e '' ((↑) ⁻¹' I₂ j), ?_, ?_⟩
        · intro j
          simp only [M₂', Matroid.mapEquiv_indep_iff, Matroid.restrictSubtype_indep_iff,
            Matroid.deleteElem_indep_iff]
          have hsub : (↑) '' (e.symm '' (e '' ((↑) ⁻¹' I₂ j))) ⊆ I₂ j := by
            intro y hy
            rcases hy with ⟨z, hz, rfl⟩
            rw [Equiv.symm_image_image] at hz
            exact hz
          refine ⟨(hI₂_ind j).subset hsub, ?_⟩
          intro hxmem
          rcases hxmem with ⟨z, _, hzx⟩
          exact z.property (by simpa using hzx)
        · intro y _
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hI₂_cov (Set.mem_univ (e.symm y).val))
          exact Set.mem_iUnion.mpr ⟨j, e.symm y, hj, Equiv.apply_symm_apply e y⟩
      have hlt : n - 1 < n := by omega
      obtain ⟨S', hS'_ind, hS'_cov⟩ := ih (n - 1) hlt k hk M₁' M₂' hE₁' hE₂' hI₁' hI₂'
      let T : Fin (k + 1) → Set (Fin n) := fun j => (↑) '' (e.symm '' S' j)
      have hT_ind : ∀ j, M₁.Indep (T j) ∧ M₂.Indep (T j) := by
        intro j
        obtain ⟨h1j, h2j⟩ := hS'_ind j
        simp only [M₁', M₂', Matroid.mapEquiv_indep_iff, Matroid.restrictSubtype_indep_iff,
          Matroid.deleteElem_indep_iff] at h1j h2j
        exact ⟨h1j.1, h2j.1⟩
      refine ⟨fun j => if j = 0 then insert x (T j) else T j, ?_, ?_⟩
      · intro j
        dsimp only
        split_ifs
        · exact ⟨hx₁.insert_indep_of_indep (hT_ind j).1, hx₂.insert_indep_of_indep (hT_ind j).2⟩
        · exact hT_ind j
      · ext y
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hyx : y = x
        · exact ⟨0, by simp [hyx]⟩
        · have hyc : y ∈ ({x}ᶜ : Set (Fin n)) := by simpa using hyx
          have hmem : e ⟨y, hyc⟩ ∈ ⋃ j, S' j := by rw [hS'_cov]; trivial
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
          refine ⟨j, ?_⟩
          have hyT : y ∈ T j := ⟨⟨y, hyc⟩, ⟨e ⟨y, hyc⟩, hj, Equiv.symm_apply_apply e _⟩, rfl⟩
          split_ifs
          · exact Set.mem_insert_of_mem x hyT
          · exact hyT
    · have hnc : ∀ x, ¬ (M₁.IsColoop x ∧ M₂.IsColoop x) := fun x h => hcol ⟨x, h⟩
      have hJ₁ := disjointify_cover hI₁
      have hJ₂ := disjointify_cover hI₂
      by_cases hk2 : k = 2
      · subst hk2
        exact h1 n M₁ M₂ (by omega) hE₁ hE₂ hnc hJ₁ hJ₂
      · exact h2 k n M₁ M₂ (by omega) (by omega) hE₁ hE₂ hnc hJ₁ hJ₂

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_aharoni_berger_ziv_common_independent_set_cover.main := by
  intro h1 h2 k hk α E M₁ M₂ hEfin hE₁ hE₂ hI₁ hI₂
  classical
  let _ : Fintype E := hEfin.fintype
  let n : ℕ := Fintype.card E
  let e : E ≃ Fin n := Fintype.equivFin E
  let M₁' : Matroid (Fin n) := (M₁.restrictSubtype E).mapEquiv e
  let M₂' : Matroid (Fin n) := (M₂.restrictSubtype E).mapEquiv e
  have hE₁' : M₁'.E = Set.univ := by simp [M₁']
  have hE₂' : M₂'.E = Set.univ := by simp [M₂']
  have hI₁' : ∃ I : Fin k → Set (Fin n), (∀ j, M₁'.Indep (I j)) ∧ Set.univ ⊆ ⋃ j, I j := by
    obtain ⟨I₁, hI₁_ind, hI₁_cov⟩ := hI₁
    refine ⟨fun j => e '' ((↑) ⁻¹' I₁ j), ?_, ?_⟩
    · intro j
      simp only [M₁', Matroid.mapEquiv_indep_iff, Matroid.restrictSubtype_indep_iff]
      refine (hI₁_ind j).subset ?_
      intro y hy
      rcases hy with ⟨z, hz, rfl⟩
      rw [Equiv.symm_image_image] at hz
      exact hz
    · intro y _
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hI₁_cov (e.symm y).property)
      exact Set.mem_iUnion.mpr ⟨j, e.symm y, hj, Equiv.apply_symm_apply e y⟩
  have hI₂' : ∃ I : Fin k → Set (Fin n), (∀ j, M₂'.Indep (I j)) ∧ Set.univ ⊆ ⋃ j, I j := by
    obtain ⟨I₂, hI₂_ind, hI₂_cov⟩ := hI₂
    refine ⟨fun j => e '' ((↑) ⁻¹' I₂ j), ?_, ?_⟩
    · intro j
      simp only [M₂', Matroid.mapEquiv_indep_iff, Matroid.restrictSubtype_indep_iff]
      refine (hI₂_ind j).subset ?_
      intro y hy
      rcases hy with ⟨z, hz, rfl⟩
      rw [Equiv.symm_image_image] at hz
      exact hz
    · intro y _
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hI₂_cov (e.symm y).property)
      exact Set.mem_iUnion.mpr ⟨j, e.symm y, hj, Equiv.apply_symm_apply e y⟩
  obtain ⟨S', hS'_ind, hS'_cov⟩ := reduce_fin h1 h2 n k hk M₁' M₂' hE₁' hE₂' hI₁' hI₂'
  refine ⟨fun j => (↑) '' (e.symm '' S' j), ?_, ?_⟩
  · intro j
    obtain ⟨h1j, h2j⟩ := hS'_ind j
    simp only [M₁', M₂', Matroid.mapEquiv_indep_iff, Matroid.restrictSubtype_indep_iff] at h1j h2j
    exact ⟨h1j, h2j⟩
  · ext x
    constructor
    · intro hx
      have hmem : e ⟨x, hx⟩ ∈ ⋃ j, S' j := by rw [hS'_cov]; trivial
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      exact Set.mem_iUnion.mpr ⟨j, ⟨x, hx⟩, ⟨e ⟨x, hx⟩, hj, Equiv.symm_apply_apply e _⟩, rfl⟩
    · intro hx
      obtain ⟨j, ⟨z, _, rfl⟩⟩ := Set.mem_iUnion.mp hx
      exact z.property

end OMA.R_aharoni_berger_ziv_common_independent_set_cover_R1
