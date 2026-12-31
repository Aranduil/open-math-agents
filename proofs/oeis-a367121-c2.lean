import OMAStatements.S_oeis_a367121_c2
import Mathlib

/-!
# Proof of oeis-a367121-c2

1. Lines in an open convex set U. The regions are the nonempty sign cells of the affine functions of the lines (`components`). Adding
   a line adds as many cells as it has cells itself (`step`), and a line is cut into 1 + (number of crossings on it) pieces. So there are
   1 + lines + crossings regions if no three lines meet in U (`count_Sg`).
2. The square. The chord between two boundary points is the part of their line inside the square (`between`, `only_two`). Three of the
   points in cyclic order make a left turn unless they lie on one side (`turn`), so two chords cross inside the square exactly
   when their ends interleave (`meet_iff`).
3. The count. Chords inside the square are the pairs of points that lie on no common side (`card_two`), and crossings are the sets of
   four points of which at most two lie on each side (`card_four`, `cross_card`).
4. General placements. For a finite general set of boundary points all but finitely many further boundary points keep it general
   (`extend`), so n points can be added to each side one by one (`exists_sets`).
-/

namespace OMA.P_oeis_a367121_c2
open OMA.S_oeis_a367121_c2 Finset Filter Topology

private abbrev E := ℝ × ℝ


private lemma comp_card {ι : Type*} [DecidableEq ι] (X : Set E) (C : Finset ι) (R : ι → Set E)
    (ho : ∀ p ∈ C, IsOpen (R p)) (hc : ∀ p ∈ C, IsPreconnected (R p)) (hne : ∀ p ∈ C, (R p).Nonempty)
    (hd : ∀ p ∈ C, ∀ q ∈ C, ∀ z, z ∈ R p → z ∈ R q → p = q) (hX : ∀ z, z ∈ X ↔ ∃ p ∈ C, z ∈ R p) :
    Nat.card (ConnectedComponents X) = C.card := by
  choose! f hf using hne
  have fX : ∀ p ∈ C, f p ∈ X := fun p hp => (hX _).mpr ⟨p, hp, hf p hp⟩
  let g : C → ConnectedComponents X := fun p => ConnectedComponents.mk ⟨f p, fX p p.2⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
      have hcl : IsClopen (Subtype.val ⁻¹' R p : Set X) := by
        refine ⟨⟨?_⟩, (ho p hp).preimage continuous_subtype_val⟩
        have : (Subtype.val ⁻¹' R p : Set X)ᶜ = ⋃ q ∈ C.erase p, (Subtype.val ⁻¹' R q : Set X) := by
          ext ⟨z, hz⟩
          simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, mem_erase, exists_prop]
          constructor
          · intro h1
            obtain ⟨q, hq, h2⟩ := (hX z).mp hz
            exact ⟨q, ⟨fun h3 => h1 (h3 ▸ h2), hq⟩, h2⟩
          · rintro ⟨q, ⟨h1, hq⟩, h2⟩ h3
            exact h1 (hd q hq p hp z h2 h3)
        rw [this]
        exact isOpen_biUnion fun q hq => (ho q (mem_of_mem_erase hq)).preimage continuous_subtype_val
      have h1 : (⟨f q, fX q hq⟩ : X) ∈ connectedComponent (⟨f p, fX p hp⟩ : X) := by
        rw [ConnectedComponents.coe_eq_coe.mp h]; exact mem_connectedComponent
      have h2 : f q ∈ R p := hcl.connectedComponent_subset (x := ⟨f p, fX p hp⟩) (hf p hp) h1
      exact Subtype.ext (hd p hp q hq _ h2 (hf q hq))
    · intro c
      obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨p, hp, h1⟩ := (hX z).mp hz
      refine ⟨⟨p, hp⟩, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
      have h2 : IsPreconnected (Subtype.val ⁻¹' R p : Set X) := by
        rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Set.image_preimage_eq_of_subset]
        · exact hc p hp
        · intro w hw; exact ⟨⟨w, (hX w).mpr ⟨p, hp, hw⟩⟩, rfl⟩
      exact h2.subset_connectedComponent (x := ⟨z, hz⟩) h1
        (show (⟨f p, fX p hp⟩ : X) ∈ (Subtype.val ⁻¹' R p : Set X) from hf p hp)
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card, Fintype.card_coe]

section arr
variable {ι : Type*} [DecidableEq ι] (f : ι → E →ᵃ[ℝ] ℝ)

/-- The sign patterns of the functions `f i`, `i ∈ F`, at the points of `A` where none of them vanishes. A pattern is
given by the set of the positive functions. -/
private def Sg (A : Set E) (F : Finset ι) : Set (Finset ι) :=
  {s | ∃ x ∈ A, (∀ i ∈ F, f i x ≠ 0) ∧ s = F.filter fun i => 0 < f i x}

omit [DecidableEq ι] in
private lemma Sg_finite (A : Set E) (F : Finset ι) : (Sg f A F).Finite := by
  refine (F.powerset : Finset (Finset ι)).finite_toSet.subset ?_
  rintro s ⟨x, -, -, rfl⟩
  exact mem_coe.2 (mem_powerset.2 (filter_subset _ _))

omit [DecidableEq ι] in
private lemma f_cont (i : ι) : Continuous (f i) := (f i).continuous_of_finiteDimensional

omit [DecidableEq ι] in
private lemma f_line (i : ι) (x v : E) (t : ℝ) : f i (x + t • v) = f i x + t * (f i).linear v := by
  have := (f i).map_vadd x (t • v)
  simp only [vadd_eq_add, map_smul, smul_eq_mul] at this
  rw [add_comm x, this, add_comm]

omit [DecidableEq ι] in
private lemma f_seg (i : ι) (x y : E) (t : ℝ) :
    f i ((1 - t) • x + t • y) = (1 - t) * f i x + t * f i y := by
  have h := f_line f i x (y - x) t
  have h2 : (f i).linear (y - x) = f i y - f i x := by
    have := (f i).linearMap_vsub y x
    simpa using this
  rw [h2] at h
  have h3 : (1 - t) • x + t • y = x + t • (y - x) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [h3, h]; ring

/-- Adding one line: the new patterns are the old ones and those that occur on the new line. -/
private lemma step {A : Set E} (hA : Convex ℝ A) {F : Finset ι} {a : ι} (ha : a ∉ F)
    (hv : ∀ x ∈ A, f a x = 0 → ∃ v, (f a).linear v ≠ 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ A) :
    (Sg f A (insert a F)).ncard = (Sg f A F).ncard + (Sg f (A ∩ {x | f a x = 0}) F).ncard := by
  set N : Set (Finset ι) := {s | ∃ x ∈ A, f a x < 0 ∧ (∀ i ∈ F, f i x ≠ 0) ∧ s = F.filter fun i => 0 < f i x}
  set P : Set (Finset ι) := {s | ∃ x ∈ A, 0 < f a x ∧ (∀ i ∈ F, f i x ≠ 0) ∧ s = F.filter fun i => 0 < f i x}
  have hN : N ⊆ Sg f A F := fun s ⟨x, h1, _, h3⟩ => ⟨x, h1, h3⟩
  have hP : P ⊆ Sg f A F := fun s ⟨x, h1, _, h3⟩ => ⟨x, h1, h3⟩
  have fN := (Sg_finite f A F).subset hN
  have fP := (Sg_finite f A F).subset hP
  have h1 : Sg f A (insert a F) = N ∪ (insert a) '' P := by
    ext s
    constructor
    · rintro ⟨x, hx, hne, rfl⟩
      have h0 := hne a (mem_insert_self _ _)
      have h' : ∀ i ∈ F, f i x ≠ 0 := fun i hi => hne i (mem_insert_of_mem hi)
      rcases lt_or_gt_of_ne h0 with h | h
      · left
        exact ⟨x, hx, h, h', by rw [filter_insert, if_neg (not_lt.2 h.le)]⟩
      · right
        exact ⟨_, ⟨x, hx, h, h', rfl⟩, by rw [filter_insert, if_pos h]⟩
    · rintro (⟨x, hx, h, h', rfl⟩ | ⟨_, ⟨x, hx, h, h', rfl⟩, rfl⟩)
      · refine ⟨x, hx, ?_, by rw [filter_insert, if_neg (not_lt.2 h.le)]⟩
        simp only [mem_insert, forall_eq_or_imp]
        exact ⟨h.ne, h'⟩
      · refine ⟨x, hx, ?_, by rw [filter_insert, if_pos h]⟩
        simp only [mem_insert, forall_eq_or_imp]
        exact ⟨h.ne', h'⟩
  have small : ∀ x ∈ A, f a x = 0 → (∀ i ∈ F, f i x ≠ 0) → ∃ y ∈ A, ∃ z ∈ A, 0 < f a y ∧ f a z < 0 ∧
      ∀ i ∈ F, (f i y ≠ 0 ∧ (0 < f i y ↔ 0 < f i x)) ∧ (f i z ≠ 0 ∧ (0 < f i z ↔ 0 < f i x)) := by
    intro x hx h0 hne
    obtain ⟨v, hv0, hvA⟩ := hv x hx h0
    have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ F, f i (x + t • v) ≠ 0 ∧ (0 < f i (x + t • v) ↔ 0 < f i x) := by
      rw [Filter.eventually_all_finset]
      intro i hi
      have hc : ContinuousAt (fun t : ℝ => f i (x + t • v)) 0 :=
        ((f_cont f i).comp (by fun_prop)).continuousAt
      have e0 : f i (x + (0 : ℝ) • v) = f i x := by simp
      rcases lt_or_gt_of_ne (hne i hi) with h | h
      · filter_upwards [hc.eventually_lt continuousAt_const (by simpa using h : f i (x + (0 : ℝ) • v) < 0)] with t ht
        exact ⟨ht.ne, iff_of_false (not_lt.2 ht.le) (not_lt.2 h.le)⟩
      · filter_upwards [continuousAt_const.eventually_lt hc (by simpa using h : 0 < f i (x + (0 : ℝ) • v))] with t ht
        exact ⟨ht.ne', iff_of_true ht h⟩
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (hvA.and hs)
    have h1 := H (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    have h2 := H (y := -(ε / 2)) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
    have e1 := f_line f a x v (ε / 2)
    have e2 := f_line f a x v (-(ε / 2))
    rw [h0, zero_add] at e1 e2
    rcases lt_or_gt_of_ne hv0 with h | h
    · exact ⟨_, h2.1, _, h1.1, by rw [e2]; nlinarith, by rw [e1]; nlinarith, fun i hi => ⟨h2.2 i hi, h1.2 i hi⟩⟩
    · exact ⟨_, h1.1, _, h2.1, by rw [e1]; positivity, by rw [e2]; nlinarith, fun i hi => ⟨h1.2 i hi, h2.2 i hi⟩⟩
  have h2 : N ∪ P = Sg f A F := by
    refine Set.Subset.antisymm (Set.union_subset hN hP) ?_
    rintro s ⟨x, hx, hne, rfl⟩
    rcases lt_trichotomy (f a x) 0 with h | h | h
    · exact .inl ⟨x, hx, h, hne, rfl⟩
    · obtain ⟨y, hy, _, _, h1, _, H⟩ := small x hx h hne
      exact .inr ⟨y, hy, h1, fun i hi => (H i hi).1.1, filter_congr fun i hi => (H i hi).1.2.symm⟩
    · exact .inr ⟨x, hx, h, hne, rfl⟩
  have h3 : N ∩ P = Sg f (A ∩ {x | f a x = 0}) F := by
    ext s
    constructor
    · rintro ⟨⟨x, hx, h1, h2, rfl⟩, ⟨y, hy, g1, g2, h⟩⟩
      set t := f a x / (f a x - f a y)
      have hd : f a x - f a y < 0 := by linarith
      have t0 : 0 < t := div_pos_of_neg_of_neg h1 hd
      have t1 : t < 1 := by rw [div_lt_one_of_neg hd]; linarith
      have key : ∀ i ∈ F, f i ((1 - t) • x + t • y) ≠ 0 ∧ (0 < f i ((1 - t) • x + t • y) ↔ 0 < f i x) := by
        intro i hi
        have hiff : 0 < f i x ↔ 0 < f i y := by
          have := Finset.ext_iff.1 h i
          simpa [hi] using this
        rw [f_seg]
        rcases lt_or_gt_of_ne (h2 i hi) with h' | h'
        · have : f i y < 0 := lt_of_le_of_ne (not_lt.1 fun h'' => absurd (hiff.2 h'') (not_lt.2 h'.le)) (g2 i hi)
          have : (1 - t) * f i x + t * f i y < 0 := by nlinarith
          exact ⟨this.ne, iff_of_false (not_lt.2 this.le) (not_lt.2 h'.le)⟩
        · have h'' := hiff.1 h'
          have : 0 < (1 - t) * f i x + t * f i y := by nlinarith
          exact ⟨this.ne', iff_of_true this h'⟩
      refine ⟨_, ⟨hA hx hy (by linarith) t0.le (by ring), ?_⟩, fun i hi => (key i hi).1,
        filter_congr fun i hi => (key i hi).2.symm⟩
      rw [Set.mem_ofPred_eq, f_seg]
      have : t * (f a x - f a y) = f a x := div_mul_cancel₀ _ hd.ne
      linarith
    · rintro ⟨x, ⟨hx, h0⟩, hne, rfl⟩
      obtain ⟨y, hy, z, hz, h1, h2, H⟩ := small x hx h0 hne
      exact ⟨⟨z, hz, h2, fun i hi => (H i hi).2.1, filter_congr fun i hi => (H i hi).2.2.symm⟩,
        ⟨y, hy, h1, fun i hi => (H i hi).1.1, filter_congr fun i hi => (H i hi).1.2.symm⟩⟩
  have haF : ∀ s ∈ Sg f A F, a ∉ s := by
    rintro s ⟨x, -, -, rfl⟩ h
    exact ha (mem_filter.1 h).1
  rw [h1, Set.ncard_union_eq ?_ fN (fP.image _), Set.InjOn.ncard_image, ← h2, ← h3, Set.ncard_union_add_ncard_inter _ _ fN fP]
  · intro s hs t ht hst
    have := congrArg (fun u => u.erase a) hst
    simpa [erase_insert (haF s (hP hs)), erase_insert (haF t (hP ht))] using this
  · rw [Set.disjoint_left]
    rintro s hs ⟨t, -, rfl⟩
    exact haF _ (hN hs) (mem_insert_self _ _)

/-- Two of the lines meet in `U`. -/
private def Meet (U : Set E) (i j : ι) : Prop := ∃ z ∈ U, f i z = 0 ∧ f j z = 0

open Classical in
/-- The number of regions of an arrangement of lines in an open convex set. -/
private lemma count_Sg {U : Set E} (hU : Convex ℝ U) (hO : IsOpen U) (hne : U.Nonempty) (F : Finset ι)
    (h1 : ∀ i ∈ F, (∃ z ∈ U, f i z = 0) ∧ ∃ v, (f i).linear v ≠ 0)
    (h2 : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ z ∈ U, f i z = 0 → f j z = 0 →
      (∃ v, (f i).linear v = 0 ∧ (f j).linear v ≠ 0) ∧ ∀ w ∈ U, f i w = 0 → f j w = 0 → w = z)
    (h3 : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F, i ≠ j → i ≠ k → j ≠ k → ∀ z ∈ U, f i z = 0 → f j z = 0 → f k z ≠ 0) :
    (Sg f U F).ncard = 1 + F.card +
      ((F.powersetCard 2).filter fun s => ∃ z ∈ U, ∀ i ∈ s, f i z = 0).card := by
  have hev : ∀ x ∈ U, ∀ v : E, ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ U := by
    intro x hx v
    have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    exact hc.eventually_mem (hO.mem_nhds (by simpa using hx))
  have empty : ∀ A : Set E, A.Nonempty → (Sg f A ∅).ncard = 1 := by
    rintro A ⟨x, hx⟩
    rw [Set.ncard_eq_one]
    refine ⟨∅, ?_⟩
    ext s
    constructor
    · rintro ⟨x, -, -, rfl⟩
      simp
    · rintro rfl
      exact ⟨x, hx, by simp, by simp⟩
  -- the patterns on one line
  have line : ∀ a ∈ F, ∀ G ⊆ F, a ∉ G →
      (Sg f (U ∩ {x | f a x = 0}) G).ncard = 1 + (G.filter fun g => Meet f U a g).card := by
    intro a ha G
    induction G using Finset.induction_on with
    | empty =>
      intro _ _
      obtain ⟨⟨z, hz, hz0⟩, -⟩ := h1 a ha
      rw [empty _ (⟨z, ⟨hz, hz0⟩⟩ : (U ∩ {x | f a x = 0}).Nonempty)]; simp
    | insert g G hg ih =>
      intro hG haG
      have hgF : g ∈ F := hG (mem_insert_self _ _)
      have hGF : G ⊆ F := fun i hi => hG (mem_insert_of_mem hi)
      have hag : a ≠ g := fun h => haG (h ▸ mem_insert_self _ _)
      have haG' : a ∉ G := fun h => haG (mem_insert_of_mem h)
      have hconv : Convex ℝ (U ∩ {x | f a x = 0}) := by
        refine hU.inter fun x hx y hy s t hs ht hst => ?_
        obtain rfl : s = 1 - t := by linarith
        rw [Set.mem_ofPred_eq] at hx hy ⊢
        rw [f_seg, hx, hy]; ring
      rw [step f hconv hg, ih hGF haG', filter_insert]
      · by_cases hm : Meet f U a g
        · rw [if_pos hm]
          obtain ⟨z, hz, z1, z2⟩ := hm
          have huniq := (h2 a ha g hgF hag z hz z1 z2).2
          have : Sg f (U ∩ {x | f a x = 0} ∩ {x | f g x = 0}) G = {G.filter fun i => 0 < f i z} := by
            ext s
            constructor
            · rintro ⟨x, ⟨⟨hx, x1⟩, x2⟩, -, rfl⟩
              rw [huniq x hx x1 x2]; rfl
            · rintro rfl
              refine ⟨z, ⟨⟨hz, z1⟩, z2⟩, fun i hi => ?_, rfl⟩
              exact h3 a ha g hgF i (hGF hi) hag (fun h => haG' (h ▸ hi)) (fun h => hg (h ▸ hi)) z hz z1 z2
          rw [this, Set.ncard_singleton, card_insert_of_notMem (by simp [hg])]
          ring
        · have : Sg f (U ∩ {x | f a x = 0} ∩ {x | f g x = 0}) G = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro s ⟨x, ⟨⟨hx, x1⟩, x2⟩, -⟩
            exact hm ⟨x, hx, x1, x2⟩
          rw [this, Set.ncard_empty, if_neg hm, add_zero]
      · rintro x ⟨hx, x1⟩ x2
        obtain ⟨v, v1, v2⟩ := (h2 a ha g hgF hag x hx x1 x2).1
        refine ⟨v, v2, (hev x hx v).mono fun t ht => ⟨ht, ?_⟩⟩
        rw [Set.mem_ofPred_eq, f_line, x1, v1]; ring
  have main : ∀ G ⊆ F, (Sg f U G).ncard = 1 + G.card +
      ((G.powersetCard 2).filter fun s => ∃ z ∈ U, ∀ i ∈ s, f i z = 0).card := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; rw [empty _ hne]; simp
    | insert g G hg ih =>
      intro hG
      have hgF : g ∈ F := hG (mem_insert_self _ _)
      have hGF : G ⊆ F := fun i hi => hG (mem_insert_of_mem hi)
      rw [step f hU hg, ih hGF, line g hgF G hGF hg, card_insert_of_notMem hg, powersetCard_succ_insert hg,
        filter_union, card_union_of_disjoint, filter_image, card_image_of_injOn, powersetCard_one, filter_map, card_map]
      · have : (G.filter fun j => Meet f U g j) = G.filter ((fun s => ∃ z ∈ U, ∀ i ∈ insert g s, f i z = 0) ∘
            (⟨fun j => ({j} : Finset ι), singleton_injective⟩ : ι ↪ Finset ι)) := by
          refine filter_congr fun j _ => ?_
          simp [Meet]
        rw [this]; ring
      · intro s hs t ht hst
        have hs' := (mem_powersetCard.1 (mem_filter.1 hs).1).1
        have ht' := (mem_powersetCard.1 (mem_filter.1 ht).1).1
        have := congrArg (fun u => u.erase g) hst
        simpa [erase_insert (fun h => hg (hs' h)), erase_insert (fun h => hg (ht' h))] using this
      · refine disjoint_filter_filter ?_
        rw [disjoint_left]
        intro s hs hs'
        obtain ⟨t, -, rfl⟩ := mem_image.1 hs'
        exact hg ((mem_powersetCard.1 hs).1 (mem_insert_self _ _))
      · intro x hx _
        obtain ⟨v, hv⟩ := (h1 g hgF).2
        exact ⟨v, hv, hev x hx v⟩
  exact main F le_rfl

open Classical in
/-- The connected components are the nonempty sign cells. -/
private lemma components {U : Set E} (hU : Convex ℝ U) (hO : IsOpen U) (F : Finset ι) (X : Set E)
    (hX : ∀ z, z ∈ X ↔ z ∈ U ∧ ∀ i ∈ F, f i z ≠ 0) :
    Nat.card (ConnectedComponents X) = (Sg f U F).ncard := by
  have fin := Sg_finite f U F
  rw [Set.ncard_eq_toFinset_card _ fin]
  let R : Finset ι → Set E := fun s => U ∩ ⋂ i ∈ F, {z | if i ∈ s then 0 < f i z else f i z < 0}
  have memR : ∀ s z, z ∈ R s ↔ z ∈ U ∧ ∀ i ∈ F, if i ∈ s then 0 < f i z else f i z < 0 := by
    intro s z
    simp [R]
  have half : ∀ i, ∀ s : Finset ι, IsOpen {z | if i ∈ s then 0 < f i z else f i z < 0} ∧
      Convex ℝ {z | if i ∈ s then 0 < f i z else f i z < 0} := by
    intro i s
    have hc := f_cont f i
    split_ifs with h
    · refine ⟨isOpen_lt continuous_const hc, fun x hx y hy a b ha hb hab => ?_⟩
      obtain rfl : a = 1 - b := by linarith
      rw [Set.mem_ofPred_eq] at hx hy ⊢
      rw [f_seg]
      rcases hb.eq_or_lt with rfl | hb
      · simpa using hx
      · nlinarith [mul_nonneg ha hx.le, mul_pos hb hy]
    · refine ⟨isOpen_lt hc continuous_const, fun x hx y hy a b ha hb hab => ?_⟩
      obtain rfl : a = 1 - b := by linarith
      rw [Set.mem_ofPred_eq] at hx hy ⊢
      rw [f_seg]
      rcases hb.eq_or_lt with rfl | hb
      · simpa using hx
      · nlinarith [mul_nonneg ha (neg_nonneg.2 hx.le), mul_pos hb (neg_pos.2 hy)]
  refine comp_card X fin.toFinset R (fun s _ => ?_) (fun s _ => ?_) ?_ ?_ ?_
  · exact hO.inter (isOpen_biInter_finset fun i _ => (half i s).1)
  · exact (hU.inter (convex_iInter₂ fun i _ => (half i s).2)).isPreconnected
  · rintro s hs
    obtain ⟨x, hx, hne, rfl⟩ := fin.mem_toFinset.1 hs
    refine ⟨x, (memR _ _).2 ⟨hx, fun i hi => ?_⟩⟩
    split_ifs with h
    · exact (mem_filter.1 h).2
    · exact lt_of_le_of_ne (not_lt.1 fun h' => h (mem_filter.2 ⟨hi, h'⟩)) (hne i hi)
  · intro s hs t ht z hz hz'
    obtain ⟨x, -, -, rfl⟩ := fin.mem_toFinset.1 hs
    obtain ⟨y, -, -, rfl⟩ := fin.mem_toFinset.1 ht
    have h1 := ((memR _ _).1 hz).2
    have h2 := ((memR _ _).1 hz').2
    ext i
    by_cases hi : i ∈ F
    · have a1 := h1 i hi
      have a2 := h2 i hi
      by_cases c1 : i ∈ F.filter (fun i => 0 < f i x) <;> by_cases c2 : i ∈ F.filter (fun i => 0 < f i y) <;>
        simp only [c1, c2, if_true, if_false] at a1 a2 ⊢ <;> linarith
    · simp [hi]
  · intro z
    rw [hX]
    constructor
    · rintro ⟨hz, hne⟩
      refine ⟨F.filter fun i => 0 < f i z, fin.mem_toFinset.2 ⟨z, hz, hne, rfl⟩, (memR _ _).2 ⟨hz, fun i hi => ?_⟩⟩
      split_ifs with h
      · exact (mem_filter.1 h).2
      · exact lt_of_le_of_ne (not_lt.1 fun h' => h (mem_filter.2 ⟨hi, h'⟩)) (hne i hi)
    · rintro ⟨s, -, hz⟩
      obtain ⟨hz, h⟩ := (memR _ _).1 hz
      refine ⟨hz, fun i hi => ?_⟩
      have := h i hi
      split_ifs at this
      · exact this.ne'
      · exact this.ne
end arr


/-- The closed and the open square. -/
private def Sq : Set E := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
private def In : Set E := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

private lemma mem_Sq (z : E) : z ∈ Sq ↔ 0 ≤ z.1 ∧ z.1 ≤ 1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
  simp only [Sq, Set.mem_prod, Set.mem_Icc, and_assoc]
private lemma mem_In (z : E) : z ∈ In ↔ 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1 := by
  simp [In, Set.mem_prod, and_assoc]
private lemma In_convex : Convex ℝ In := (convex_Ioo 0 1).prod (convex_Ioo 0 1)
private lemma In_open : IsOpen In := isOpen_Ioo.prod isOpen_Ioo
private lemma In_sub {z : E} (h : z ∈ In) : z ∈ Sq := by
  rw [mem_In] at h; rw [mem_Sq]; exact ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

/-- The affine function that vanishes on the line through `p` and `q`. -/
private def cr (p q z : E) : ℝ := (q.1 - p.1) * (z.2 - p.2) - (q.2 - p.2) * (z.1 - p.1)

private noncomputable def fn (p q : E) : E →ᵃ[ℝ] ℝ :=
  ((q.1 - p.1) • LinearMap.snd ℝ ℝ ℝ - (q.2 - p.2) • LinearMap.fst ℝ ℝ ℝ).toAffineMap +
    AffineMap.const ℝ E ((q.2 - p.2) * p.1 - (q.1 - p.1) * p.2)

private lemma fn_apply (p q z : E) : fn p q z = cr p q z := by
  simp [fn, cr]; ring

private lemma fn_linear (p q v : E) : (fn p q).linear v = (q.1 - p.1) * v.2 - (q.2 - p.2) * v.1 := by
  simp [fn]

private lemma cr_seg (p q x y : E) (t : ℝ) :
    cr p q ((1 - t) • x + t • y) = (1 - t) * cr p q x + t * cr p q y := by
  simp [cr]; ring

private lemma cr_left (p q : E) : cr p q p = 0 := by simp [cr]
private lemma cr_right (p q : E) : cr p q q = 0 := by simp [cr]; ring

/-- A segment from an inner point to a point of the square stays inside, without its second end point. -/
private lemma inner {z q : E} (hz : z ∈ In) (hq : q ∈ Sq) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    (1 - t) • z + t • q ∈ In := by
  rw [mem_In] at hz ⊢
  rw [mem_Sq] at hq
  obtain ⟨a1, a2, a3, a4⟩ := hz
  obtain ⟨b1, b2, b3, b4⟩ := hq
  have h : 0 < 1 - t := by linarith
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos h a1, mul_nonneg h0 b1]
  · nlinarith [mul_pos h (sub_pos.2 a2), mul_nonneg h0 (sub_nonneg.2 b2)]
  · nlinarith [mul_pos h a3, mul_nonneg h0 b3]
  · nlinarith [mul_pos h (sub_pos.2 a4), mul_nonneg h0 (sub_nonneg.2 b4)]

private lemma on_line {p q z : E} (h : p ≠ q) (hz : cr p q z = 0) : ∃ t : ℝ, z = (1 - t) • p + t • q := by
  unfold cr at hz
  by_cases h1 : q.1 - p.1 = 0
  · have h2 : q.2 - p.2 ≠ 0 := fun h2 => h (Prod.ext (by linarith) (by linarith))
    refine ⟨(z.2 - p.2) / (q.2 - p.2), Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [h1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, or_iff_right h2] at hz
      have : q.1 = p.1 := by linarith
      rw [this]; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp; ring
  · refine ⟨(z.1 - p.1) / (q.1 - p.1), Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp; linarith

private lemma comb {p q : E} {t u l : ℝ} (z r : E) (hz : z = (1 - t) • p + t • q) (hr : r = (1 - u) • p + u • q) :
    (1 - l) • z + l • r = (1 - ((1 - l) * t + l * u)) • p + ((1 - l) * t + l * u) • q := by
  subst hz hr
  ext <;> simp <;> ring

/-- An inner point on the line through two boundary points lies strictly between them. -/
private lemma between {p q z : E} (hp : p ∈ Sq) (hp' : p ∉ In) (hq : q ∈ Sq) (hq' : q ∉ In) (hz : z ∈ In)
    (h : p ≠ q) (h0 : cr p q z = 0) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = (1 - t) • p + t • q := by
  obtain ⟨t, ht⟩ := on_line h h0
  have ep : p = (1 - (0 : ℝ)) • p + (0 : ℝ) • q := by simp
  have eq : q = (1 - (1 : ℝ)) • p + (1 : ℝ) • q := by simp
  refine ⟨t, ?_, ?_, ht⟩
  · by_contra hn
    push Not at hn
    -- `p` lies between `z` and `q`
    apply hp'
    have h1 : 0 < 1 - t := by linarith
    have h2 := inner hz hq (t := -t / (1 - t)) (div_nonneg (by linarith) h1.le) (by rw [div_lt_one h1]; linarith)
    rw [comb z q ht eq] at h2
    have h3 : (1 - -t / (1 - t)) * t + -t / (1 - t) * 1 = 0 := by field_simp; ring
    rw [h3] at h2
    simpa using h2
  · by_contra hn
    push Not at hn
    apply hq'
    have h1 : 0 < t := by linarith
    have h2 := inner hz hp (t := (t - 1) / t) (div_nonneg (by linarith) h1.le) (by rw [div_lt_one h1]; linarith)
    rw [comb z p ht ep] at h2
    have h3 : (1 - (t - 1) / t) * t + (t - 1) / t * 0 = 1 := by field_simp; ring
    rw [h3] at h2
    simpa using h2

/-- A line that contains an inner point meets the boundary only in the two known points. -/
private lemma only_two {p q z r : E} (hp : p ∈ Sq) (hp' : p ∉ In) (hq : q ∈ Sq) (hq' : q ∉ In) (hz : z ∈ In)
    (hr : r ∈ Sq) (hr' : r ∉ In) (h : p ≠ q) (h0 : cr p q z = 0) (h1 : cr p q r = 0) : r = p ∨ r = q := by
  obtain ⟨t, t0, t1, ht⟩ := between hp hp' hq hq' hz h h0
  obtain ⟨u, hu⟩ := on_line h h1
  have ep : p = (1 - (0 : ℝ)) • p + (0 : ℝ) • q := by simp
  have eq : q = (1 - (1 : ℝ)) • p + (1 : ℝ) • q := by simp
  rcases lt_trichotomy u 0 with c | c | c
  · exfalso; apply hp'
    have h1 : 0 < t - u := by linarith
    have h2 := inner hz hr (t := t / (t - u)) (div_nonneg t0.le h1.le) (by rw [div_lt_one h1]; linarith)
    rw [comb z r ht hu] at h2
    have h3 : (1 - t / (t - u)) * t + t / (t - u) * u = 0 := by field_simp; ring
    rw [h3] at h2
    simpa using h2
  · left; rw [hu, c]; simp
  rcases lt_trichotomy u 1 with d | d | d
  · exfalso; apply hr'
    rcases le_total u t with e | e
    · have h2 := inner hz hp (t := (t - u) / t) (div_nonneg (by linarith) t0.le) (by rw [div_lt_one t0]; linarith)
      rw [comb z p ht ep] at h2
      have h3 : (1 - (t - u) / t) * t + (t - u) / t * 0 = u := by field_simp; ring
      rwa [h3, ← hu] at h2
    · have h1 : 0 < 1 - t := by linarith
      have h2 := inner hz hq (t := (u - t) / (1 - t)) (div_nonneg (by linarith) h1.le) (by rw [div_lt_one h1]; linarith)
      rw [comb z q ht eq] at h2
      have h3 : (1 - (u - t) / (1 - t)) * t + (u - t) / (1 - t) * 1 = u := by field_simp; ring
      rwa [h3, ← hu] at h2
  · right; rw [hu, d]; simp
  · exfalso; apply hq'
    have h1 : 0 < u - t := by linarith
    have h2 := inner hz hr (t := (1 - t) / (u - t)) (div_nonneg (by linarith) h1.le) (by rw [div_lt_one h1]; linarith)
    rw [comb z r ht hu] at h2
    have h3 : (1 - (1 - t) / (u - t)) * t + (1 - t) / (u - t) * u = 1 := by field_simp; ring
    rw [h3] at h2
    simpa using h2

/-- Two lines through boundary points with two common inner points have the same end points. -/
private lemma same_ends {p q r s z w : E} (hp : p ∈ Sq) (hp' : p ∉ In) (hq : q ∈ Sq) (hq' : q ∉ In)
    (hr : r ∈ Sq) (hr' : r ∉ In) (hs : s ∈ Sq) (hs' : s ∉ In) (hz : z ∈ In) (hw : w ∈ In) (hzw : z ≠ w)
    (hpq : p ≠ q) (hrs : r ≠ s) (z1 : cr p q z = 0) (z2 : cr r s z = 0) (w1 : cr p q w = 0) (w2 : cr r s w = 0) :
    (r = p ∧ s = q) ∨ (r = q ∧ s = p) := by
  obtain ⟨t, t0, t1, rfl⟩ := between hr hr' hs hs' hz hrs z2
  obtain ⟨u, u0, u1, rfl⟩ := between hr hr' hs hs' hw hrs w2
  have htu : t ≠ u := by rintro rfl; exact hzw rfl
  rw [cr_seg] at z1 w1
  have e1 : (t - u) * (cr p q s - cr p q r) = 0 := by linarith
  have e2 : cr p q s = cr p q r := by
    have := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 htu); linarith
  have r0 : cr p q r = 0 := by rw [e2] at z1; linarith
  have s0 : cr p q s = 0 := by rw [e2, r0]
  have z1' : cr p q ((1 - t) • r + t • s) = 0 := by rw [cr_seg, r0, s0]; ring
  have a := only_two hp hp' hq hq' hz hr hr' hpq z1' r0
  have b := only_two hp hp' hq hq' hz hs hs' hpq z1' s0
  rcases a with rfl | rfl <;> rcases b with rfl | rfl
  · exact absurd rfl hrs
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact absurd rfl hrs

private lemma seg_iff (p q z : E) : z ∈ segment ℝ p q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1 - t) • p + t • q := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨t, h0, h1, rfl⟩
  · rintro ⟨t, h0, h1, rfl⟩; exact ⟨t, ⟨h0, h1⟩, rfl⟩

/-- For inner points, lying on the line and lying on the segment are the same. -/
private lemma seg_cr {p q z : E} (hp : p ∈ Sq) (hp' : p ∉ In) (hq : q ∈ Sq) (hq' : q ∉ In) (hz : z ∈ In)
    (h : p ≠ q) : z ∈ segment ℝ p q ↔ cr p q z = 0 := by
  rw [seg_iff]
  constructor
  · rintro ⟨t, -, -, rfl⟩
    rw [cr_seg, cr_left, cr_right]; ring
  · intro h0
    obtain ⟨t, t0, t1, ht⟩ := between hp hp' hq hq' hz h h0
    exact ⟨t, t0.le, t1.le, ht⟩

/-! ### The points -/

/-- The point at the relative position `s` on side `i`. -/
private def pr (i : Fin 4) (s : ℝ) : E := (1 - s) • corner i + s • corner (i + 1)

private lemma pr0 (s : ℝ) : pr 0 s = (s, 0) := by
  have : (0 : Fin 4) + 1 = 1 := rfl
  simp [pr, corner, this]
private lemma pr1 (s : ℝ) : pr 1 s = (1, s) := by
  have : (1 : Fin 4) + 1 = 2 := rfl
  simp [pr, corner, this]
private lemma pr2 (s : ℝ) : pr 2 s = (1 - s, 1) := by
  have : (2 : Fin 4) + 1 = 3 := rfl
  simp [pr, corner, this]
private lemma pr3 (s : ℝ) : pr 3 s = (0, 1 - s) := by
  have : (3 : Fin 4) + 1 = 0 := rfl
  simp [pr, corner, this]

/-- Three points in cyclic order make a left turn, unless they lie on one side. -/
private lemma cr_pos (i j k : Fin 4) {s t u : ℝ} (s0 : 0 ≤ s) (s1 : s < 1) (t0 : 0 ≤ t) (t1 : t < 1) (u0 : 0 ≤ u)
    (u1 : u < 1) (hij : i < j ∨ (i = j ∧ s < t)) (hjk : j < k ∨ (j = k ∧ t < u)) (h1 : ¬ (i = j ∧ j = k))
    (h2 : i = j → k = i + 1 → 0 < u) (h3 : i = 0 → j = 3 → k = 3 → 0 < s) :
    0 < cr (pr i s) (pr j t) (pr k u) := by
  have a1 := mul_nonneg s0 t0
  have a2 := mul_nonneg s0 u0
  have a3 := mul_nonneg t0 u0
  have a4 := mul_pos (sub_pos.2 s1) (sub_pos.2 t1)
  have a5 := mul_pos (sub_pos.2 s1) (sub_pos.2 u1)
  have a6 := mul_pos (sub_pos.2 t1) (sub_pos.2 u1)
  have b1 : 0 < 1 - s := by linarith
  have b2 : 0 < 1 - t := by linarith
  have b3 : 0 < 1 - u := by linarith
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hjk h1 h2 h3 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pr0, pr1, pr2, pr3, cr] <;>
    nlinarith

private lemma pr_mem (i : Fin 4) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : pr i s ∈ Sq ∧ pr i s ∉ In := by
  rw [mem_Sq, mem_In]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pr0, pr1, pr2, pr3] <;>
    (constructor; (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith); (rintro ⟨h1, h2, h3, h4⟩; linarith))

/-- The indices of the points, in cyclic order. -/
private abbrev V (n : ℕ) := Fin (4 * (n + 1))
private def ix {n : ℕ} (m : V n) : Fin 4 × Fin (n + 1) := finProdFinEquiv.symm m
private def pt {n : ℕ} (x : Fin 4 → Fin (n + 1) → ℝ) (m : V n) : E := point x (ix m)

private lemma ix_lt {n : ℕ} {p q : V n} (h : p < q) :
    (ix p).1 < (ix q).1 ∨ ((ix p).1 = (ix q).1 ∧ (ix p).2 < (ix q).2) := by
  have hp : (p : ℕ) = (ix p).2 + (n + 1) * (ix p).1 := by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply p]
    rfl
  have hq : (q : ℕ) = (ix q).2 + (n + 1) * (ix q).1 := by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply q]
    rfl
  have h' : (p : ℕ) < q := h
  rw [hp, hq] at h'
  have b1 := (ix p).2.2
  have b2 := (ix q).2.2
  rcases lt_trichotomy (ix p).1 (ix q).1 with c | c | c
  · exact .inl c
  · refine .inr ⟨c, ?_⟩
    rw [c] at h'
    exact Fin.lt_def.2 (by omega)
  · exfalso
    have c' : ((ix q).1 : ℕ) + 1 ≤ (ix p).1 := c
    have := Nat.mul_le_mul_left (n + 1) c'
    rw [Nat.mul_add] at this
    omega

/-- The point `p` lies on the closed side `i`. -/
private def on {n : ℕ} (i : Fin 4) (p : V n) : Prop := (ix p).1 = i ∨ ((ix p).1 = i + 1 ∧ (ix p).2 = 0)
/-- Two points lie on a common side. -/
private def cs {n : ℕ} (p q : V n) : Prop := ∃ i, on i p ∧ on i q

private lemma cs_symm {n : ℕ} {p q : V n} (h : cs p q) : cs q p := h.imp fun _ h => h.symm

section
variable {n : ℕ} {x : Fin 4 → Fin (n + 1) → ℝ} (hx : Placement x)
include hx

private lemma x_nonneg (i : Fin 4) (j : Fin (n + 1)) : 0 ≤ x i j := by
  rw [← (hx i).1]; exact (hx i).2.1.monotone (Fin.zero_le j)
private lemma x_pos {i : Fin 4} {j : Fin (n + 1)} (h : j ≠ 0) : 0 < x i j := by
  rw [← (hx i).1]; exact (hx i).2.1 (Fin.pos_of_ne_zero h)

private lemma pt_mem (p : V n) : pt x p ∈ Sq ∧ pt x p ∉ In :=
  pr_mem _ (x_nonneg hx _ _) ((hx _).2.2 _).le

private lemma turn {p q r : V n} (h1 : p < q) (h2 : q < r) (h : ∀ i, ¬ (on i p ∧ on i q ∧ on i r)) :
    0 < cr (pt x p) (pt x q) (pt x r) := by
  refine cr_pos (ix p).1 (ix q).1 (ix r).1 (x_nonneg hx _ _) ((hx _).2.2 _) (x_nonneg hx _ _) ((hx _).2.2 _)
    (x_nonneg hx _ _) ((hx _).2.2 _) ?_ ?_ ?_ ?_ ?_
  · rcases ix_lt h1 with c | ⟨c, d⟩
    · exact .inl c
    · exact .inr ⟨c, by rw [c]; exact (hx _).2.1 d⟩
  · rcases ix_lt h2 with c | ⟨c, d⟩
    · exact .inl c
    · exact .inr ⟨c, by rw [c]; exact (hx _).2.1 d⟩
  · rintro ⟨c, d⟩
    exact h _ ⟨.inl rfl, .inl c.symm, .inl (d.symm.trans c.symm)⟩
  · intro c d
    apply x_pos hx
    intro e
    exact h _ ⟨.inl rfl, .inl c.symm, .inr ⟨d, e⟩⟩
  · intro c d e
    apply x_pos hx
    intro g
    exact h 3 ⟨.inr ⟨c, g⟩, .inl d, .inl e⟩

/-- The sign of the function of a chord at the other points. -/
private lemma sign_in {p q r : V n} (h1 : p < r) (h2 : r < q) (h : ¬ cs p q) : cr (pt x p) (pt x q) (pt x r) < 0 := by
  have := turn hx h1 h2 fun i hi => h ⟨i, hi.1, hi.2.2⟩
  have e : cr (pt x p) (pt x q) (pt x r) = - cr (pt x p) (pt x r) (pt x q) := by simp only [cr]; ring
  rw [e]; linarith

private lemma sign_out {p q r : V n} (h0 : p < q) (h1 : r < p ∨ q < r) (h : ¬ cs p q) :
    0 < cr (pt x p) (pt x q) (pt x r) := by
  rcases h1 with h1 | h1
  · have := turn hx h1 h0 fun i hi => h ⟨i, hi.2⟩
    have e : cr (pt x p) (pt x q) (pt x r) = cr (pt x r) (pt x p) (pt x q) := by simp only [cr]; ring
    rwa [e]
  · exact turn hx h0 h1 fun i hi => h ⟨i, hi.1, hi.2.1⟩

private lemma coord (p : V n) : ((pt x p).2 = 0 ↔ on 0 p) ∧ ((pt x p).1 = 1 ↔ on 1 p) ∧
    ((pt x p).2 = 1 ↔ on 2 p) ∧ ((pt x p).1 = 0 ↔ on 3 p) := by
  have h0 := x_nonneg hx (ix p).1 (ix p).2
  have h1 := (hx (ix p).1).2.2 (ix p).2
  have h2 : x (ix p).1 (ix p).2 = 0 ↔ (ix p).2 = 0 :=
    ⟨fun h => by by_contra c; exact (x_pos hx c).ne' h, fun h => by rw [h]; exact (hx _).1⟩
  have e : pt x p = pr (ix p).1 (x (ix p).1 (ix p).2) := rfl
  rw [e]
  unfold on
  generalize (ix p).2 = j at *
  generalize (ix p).1 = i at *
  generalize x i j = s at *
  have h3 : ¬ s = 1 := h1.ne
  have h4 : ¬ 1 = s := h1.ne'
  have e1 : (0 : Fin 4) + 1 = 1 := rfl
  have e2 : (1 : Fin 4) + 1 = 2 := rfl
  have e3 : (2 : Fin 4) + 1 = 3 := rfl
  have e4 : (3 : Fin 4) + 1 = 0 := rfl
  rw [e1, e2, e3, e4]
  fin_cases i <;> simp [pr0, pr1, pr2, pr3, h3, h2, sub_eq_zero, h4]

/-- A chord between two points that are not on a common side runs inside the square. -/
private lemma chord_in {p q : V n} (h : ¬ cs p q) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    (1 - t) • pt x p + t • pt x q ∈ In := by
  have a := (pt_mem hx p).1
  have b := (pt_mem hx q).1
  rw [mem_Sq] at a b
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  obtain ⟨c1, c2, c3, c4⟩ := coord hx p
  obtain ⟨d1, d2, d3, d4⟩ := coord hx q
  have t2 : 0 < 1 - t := by linarith
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ¬ (a = 0 ∧ b = 0) → 0 < (1 - t) * a + t * b := by
    intro a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · have : 0 < b := lt_of_le_of_ne hb fun h => hab ⟨rfl, h.symm⟩
      positivity
    · have := mul_nonneg t0.le hb
      have := mul_pos t2 ha
      linarith
  rw [mem_In]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
  refine ⟨key _ _ a1 b1 fun g => h ⟨3, c4.1 g.1, d4.1 g.2⟩, ?_, key _ _ a3 b3 fun g => h ⟨0, c1.1 g.1, d1.1 g.2⟩, ?_⟩
  · have := key (1 - (pt x p).1) (1 - (pt x q).1) (by linarith) (by linarith)
      fun g => h ⟨1, c2.1 (by linarith [g.1]), d2.1 (by linarith [g.2])⟩
    linarith
  · have := key (1 - (pt x p).2) (1 - (pt x q).2) (by linarith) (by linarith)
      fun g => h ⟨2, c3.1 (by linarith [g.1]), d3.1 (by linarith [g.2])⟩
    linarith

/-- A chord between two points on a common side stays on the boundary. -/
private lemma chord_out {p q : V n} (h : cs p q) (t : ℝ) : (1 - t) • pt x p + t • pt x q ∉ In := by
  obtain ⟨c1, c2, c3, c4⟩ := coord hx p
  obtain ⟨d1, d2, d3, d4⟩ := coord hx q
  obtain ⟨i, hp, hq⟩ := h
  rw [mem_In]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
  rintro ⟨h1, h2, h3, h4⟩
  fin_cases i
  · rw [c1.2 hp, d1.2 hq] at h3; linarith
  · rw [c2.2 hp, d2.2 hq] at h2; linarith
  · rw [c3.2 hp, d3.2 hq] at h4; linarith
  · rw [c4.2 hp, d4.2 hq] at h1; linarith

private lemma pt_ne {p q : V n} (h : ¬ cs p q) : pt x p ≠ pt x q := by
  intro e
  have h1 := chord_in hx h (t := 1 / 2) (by norm_num) (by norm_num)
  rw [← e, ← add_smul] at h1
  norm_num at h1
  exact (pt_mem hx p).2 h1

/-- Two different chords meet inside the square exactly when their end points interleave. -/
private lemma meet_iff {p q r s : V n} (hpq : p < q) (hrs : r < s) (h : ¬ cs p q) (h' : ¬ cs r s)
    (hne : ¬ (p = r ∧ q = s)) :
    (∃ z ∈ In, cr (pt x p) (pt x q) z = 0 ∧ cr (pt x r) (pt x s) z = 0) ↔
      (p < r ∧ r < q ∧ q < s) ∨ (r < p ∧ p < s ∧ s < q) := by
  have cross : ∀ {p q r s : V n}, p < q → r < s → ¬ cs p q → ¬ cs r s → p < r → r < q → q < s →
      ∃ z ∈ In, cr (pt x p) (pt x q) z = 0 ∧ cr (pt x r) (pt x s) z = 0 := by
    intro p q r s hpq hrs h h' h1 h2 h3
    have a := sign_in hx h1 h2 h
    have b := sign_out hx hpq (.inr h3) h
    set A := cr (pt x p) (pt x q) (pt x r)
    set B := cr (pt x p) (pt x q) (pt x s)
    have hd : 0 < B - A := by linarith
    refine ⟨_, chord_in hx h' (t := -A / (B - A)) (div_pos (by linarith) hd) (by rw [div_lt_one hd]; linarith), ?_, ?_⟩
    · rw [cr_seg]
      change (1 - -A / (B - A)) * A + -A / (B - A) * B = 0
      field_simp; ring
    · rw [cr_seg, cr_left, cr_right]; ring
  constructor
  · rintro ⟨z, hz, z1, z2⟩
    obtain ⟨P1, P2⟩ := pt_mem hx p
    obtain ⟨Q1, Q2⟩ := pt_mem hx q
    obtain ⟨t, t0, t1, rfl⟩ := between P1 P2 Q1 Q2 hz (pt_ne hx h) z1
    rw [cr_seg] at z2
    have t2 : 0 < 1 - t := by linarith
    by_contra hc
    have val : ∀ m : V n, (m = r ∨ m = s → cr (pt x r) (pt x s) (pt x m) = 0) ∧
        (r < m ∧ m < s → cr (pt x r) (pt x s) (pt x m) < 0) ∧
        (m < r ∨ s < m → 0 < cr (pt x r) (pt x s) (pt x m)) := by
      intro m
      refine ⟨?_, fun g => sign_in hx g.1 g.2 h', fun g => sign_out hx hrs g h'⟩
      rintro (rfl | rfl)
      · exact cr_left _ _
      · exact cr_right _ _
    obtain ⟨p1, p2, p3⟩ := val p
    obtain ⟨q1, q2, q3⟩ := val q
    have pos : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → 0 < a ∨ 0 < b → (1 - t) * a + t * b ≠ 0 := by
      intro a b ha hb hab
      have e1 := mul_nonneg t2.le ha
      have e2 := mul_nonneg t0.le hb
      rcases hab with g | g
      · have := mul_pos t2 g; linarith
      · have := mul_pos t0 g; linarith
    have neg : ∀ {a b : ℝ}, a ≤ 0 → b ≤ 0 → a < 0 ∨ b < 0 → (1 - t) * a + t * b ≠ 0 := by
      intro a b ha hb hab
      have := pos (neg_nonneg.2 ha) (neg_nonneg.2 hb) (hab.imp neg_pos.2 neg_pos.2)
      intro g; apply this; linarith
    have cases4 : ∀ m : V n, (m = r ∨ m = s) ∨ (r < m ∧ m < s) ∨ (m < r ∨ s < m) := by
      intro m
      simp only [Fin.lt_def, Fin.ext_iff]; omega
    rcases cases4 p with g | g | g <;> rcases cases4 q with g' | g' | g'
    · exfalso
      simp only [Fin.lt_def, Fin.ext_iff] at *; omega
    · exact neg (p1 g).le (q2 g').le (.inr (q2 g')) z2
    · exact pos (p1 g).ge (q3 g').le (.inr (q3 g')) z2
    · exact neg (p2 g).le (q1 g').le (.inl (p2 g)) z2
    · exact neg (p2 g).le (q2 g').le (.inl (p2 g)) z2
    · exfalso
      simp only [Fin.lt_def, Fin.ext_iff] at *; omega
    · exact pos (p3 g).le (q1 g').ge (.inl (p3 g)) z2
    · exfalso
      simp only [Fin.lt_def, Fin.ext_iff] at *; omega
    · exact pos (p3 g).le (q3 g').le (.inl (p3 g)) z2
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact cross hpq hrs h h' h1 h2 h3
    · obtain ⟨z, hz, z1, z2⟩ := cross hrs hpq h' h h1 h2 h3
      exact ⟨z, hz, z2, z1⟩
end

/-! ### The number of chords and of crossings -/

open Classical in
/-- The points on the closed side `i`. -/
private noncomputable def side (n : ℕ) (i : Fin 4) : Finset (V n) := univ.filter fun p => on i p

private lemma mem_side {n : ℕ} {i : Fin 4} {p : V n} : p ∈ side n i ↔ on i p := by simp [side]

private lemma side_card (n : ℕ) (i : Fin 4) : (side n i).card = n + 2 := by
  have : side n i = ((({i} : Finset (Fin 4)) ×ˢ (univ : Finset (Fin (n + 1)))) ∪ {(i + 1, 0)}).image finProdFinEquiv := by
    ext p
    simp only [mem_side, on, mem_image, mem_union, mem_product, mem_singleton, mem_univ, and_true]
    constructor
    · intro h
      exact ⟨ix p, h.imp id fun h => Prod.ext h.1 h.2, finProdFinEquiv.apply_symm_apply p⟩
    · rintro ⟨a, h, rfl⟩
      rw [ix, finProdFinEquiv.symm_apply_apply]
      exact h.imp id fun h => by rw [h]; exact ⟨rfl, rfl⟩
  rw [this, card_image_of_injective _ finProdFinEquiv.injective, card_union_of_disjoint, card_product]
  · simp
  · rw [disjoint_singleton_right, mem_product, mem_singleton]
    rintro ⟨h, -⟩
    have key : ∀ i : Fin 4, i + 1 ≠ i := by decide
    exact key i h

private lemma side_inter {n : ℕ} {i j : Fin 4} (h : i ≠ j) : (side n i ∩ side n j).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  rw [mem_inter, mem_side, mem_side] at hp hq
  have key : ∀ i j a b : Fin 4, i ≠ j → (a = i ∨ a = i + 1) → (a = j ∨ a = j + 1) → (b = i ∨ b = i + 1) →
      (b = j ∨ b = j + 1) → a = b ∧ ((a ≠ i) ∨ (a ≠ j)) := by decide
  have w : ∀ {i : Fin 4} {p : V n}, on i p → (ix p).1 = i ∨ (ix p).1 = i + 1 := fun h => h.imp id fun h => h.1
  have w' : ∀ {i : Fin 4} {p : V n}, on i p → (ix p).1 ≠ i → (ix p).2 = 0 := fun h h' => (h.resolve_left h').2
  obtain ⟨e, g⟩ := key i j _ _ h (w hp.1) (w hp.2) (w hq.1) (w hq.2)
  obtain ⟨-, g'⟩ := key i j _ _ h (w hq.1) (w hq.2) (w hp.1) (w hp.2)
  have p0 : (ix p).2 = 0 := g.elim (w' hp.1) (w' hp.2)
  have q0 : (ix q).2 = 0 := g'.elim (w' hq.1) (w' hq.2)
  exact finProdFinEquiv.symm.injective (Prod.ext e (p0.trans q0.symm))

/-- The number of sets with `k + 1` elements, at least `k` of them in a given set. -/
private lemma card_near {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) (k : ℕ) :
    ((univ.powersetCard (k + 1)).filter fun T => k ≤ (T ∩ A).card).card =
      A.card.choose k * (Fintype.card α - A.card) + A.card.choose (k + 1) := by
  have h : ((univ.powersetCard (k + 1)).filter fun T => k ≤ (T ∩ A).card) =
      ((A.powersetCard k) ×ˢ Aᶜ).image (fun e => insert e.2 e.1) ∪ A.powersetCard (k + 1) := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_union, mem_image, mem_product, mem_compl,
      Prod.exists]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : T ⊆ A
      · exact .inr ⟨h3, h1⟩
      · left
        obtain ⟨a, ha, ha'⟩ := not_subset.1 h3
        have h4 : T ∩ A ⊆ T.erase a := fun b hb => mem_erase.2
          ⟨fun h => ha' (h ▸ (mem_inter.1 hb).2), (mem_inter.1 hb).1⟩
        have h5 : (T.erase a).card = k := by rw [card_erase_of_mem ha, h1]; rfl
        have h6 := eq_of_subset_of_card_le h4 (by omega)
        refine ⟨T.erase a, a, ⟨⟨?_, h5⟩, ha'⟩, insert_erase ha⟩
        rw [← h6]; exact inter_subset_right
    · rintro (⟨S, a, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ | ⟨h1, h2⟩)
      · have ha : a ∉ S := fun h => h3 (h1 h)
        refine ⟨by rw [card_insert_of_notMem ha, h2], ?_⟩
        rw [← h2]
        exact card_le_card fun b hb => mem_inter.2 ⟨mem_insert_of_mem hb, h1 hb⟩
      · exact ⟨h2, by rw [inter_eq_left.2 h1, h2]; omega⟩
  rw [h, card_union_of_disjoint, card_image_of_injOn, card_product, card_powersetCard, card_powersetCard, card_compl]
  · rintro ⟨S, a⟩ hS ⟨S', a'⟩ hS' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard, mem_compl] at hS hS' e
    have ha : a ∉ S := fun h => hS.2 (hS.1.1 h)
    have ha' : a' ∉ S' := fun h => hS'.2 (hS'.1.1 h)
    have e1 : a = a' := by
      have : a ∈ insert a' S' := e ▸ mem_insert_self _ _
      exact (mem_insert.1 this).resolve_right fun h => hS.2 (hS'.1.1 h)
    subst e1
    have := congrArg (fun T => T.erase a) e
    simp only [erase_insert ha, erase_insert ha'] at this
    rw [this]
  · rw [disjoint_left]
    intro T hT hT'
    obtain ⟨⟨S, a⟩, h1, rfl⟩ := mem_image.1 hT
    exact (mem_compl.1 (mem_product.1 h1).2) ((mem_powersetCard.1 hT').1 (mem_insert_self _ _))

open Classical in
/-- The number of chords inside the square, as pairs of points. -/
private lemma card_two (n : ℕ) :
    ((univ.powersetCard 2 : Finset (Finset (V n))).filter fun T => ∀ i, ¬ T ⊆ side n i).card + 4 * (n + 2).choose 2 =
      (4 * (n + 1)).choose 2 := by
  have h := card_filter_add_card_filter_not (s := (univ.powersetCard 2 : Finset (Finset (V n))))
    (fun T => ∀ i, ¬ T ⊆ side n i)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at h
  rw [← h]
  congr 1
  have : ((univ.powersetCard 2 : Finset (Finset (V n))).filter fun T => ¬ ∀ i, ¬ T ⊆ side n i) =
      univ.biUnion fun i => (side n i).powersetCard 2 := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_biUnion, mem_univ, not_forall, not_not]
    exact ⟨fun ⟨h1, i, h2⟩ => ⟨i, h2, h1⟩, fun ⟨i, h2, h1⟩ => ⟨h1, i, h2⟩⟩
  rw [this, card_biUnion]
  · simp [side_card]
  · intro i _ j _ hij
    refine disjoint_left.2 ?_
    intro T h1 h2
    rw [mem_powersetCard] at h1 h2
    have := card_le_card (subset_inter h1.1 h2.1)
    have := side_inter (n := n) hij
    omega

open Classical in
/-- The number of crossings, as sets of four points. -/
private lemma card_four (n : ℕ) :
    ((univ.powersetCard 4 : Finset (Finset (V n))).filter fun T => ∀ i, (T ∩ side n i).card < 3).card +
      4 * ((n + 2).choose 3 * (3 * n + 2) + (n + 2).choose 4) = (4 * (n + 1)).choose 4 := by
  have h := card_filter_add_card_filter_not (s := (univ.powersetCard 4 : Finset (Finset (V n))))
    (fun T => ∀ i, (T ∩ side n i).card < 3)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at h
  rw [← h]
  congr 1
  have : ((univ.powersetCard 4 : Finset (Finset (V n))).filter fun T => ¬ ∀ i, (T ∩ side n i).card < 3) =
      univ.biUnion fun i => (univ.powersetCard (3 + 1)).filter fun T => 3 ≤ (T ∩ side n i).card := by
    ext T
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, not_forall, not_lt]
    exact ⟨fun ⟨h1, i, h2⟩ => ⟨i, h1, h2⟩, fun ⟨i, h1, h2⟩ => ⟨h1, i, h2⟩⟩
  rw [this, card_biUnion]
  · have e : 4 * (n + 1) - (n + 2) = 3 * n + 2 := by omega
    simp [card_near, side_card, e]
  · intro i _ j _ hij
    refine disjoint_left.2 ?_
    intro T h1 h2
    rw [mem_filter, mem_powersetCard] at h1 h2
    have h3 := side_inter (n := n) hij
    have h4 := card_union_add_card_inter (T ∩ side n i) (T ∩ side n j)
    have h5 : (T ∩ side n i ∪ T ∩ side n j).card ≤ T.card :=
      card_le_card (union_subset inter_subset_left inter_subset_left)
    have h6 : ((T ∩ side n i) ∩ (T ∩ side n j)).card ≤ (side n i ∩ side n j).card :=
      card_le_card (inter_subset_inter inter_subset_right inter_subset_right)
    omega

open Classical in
/-- The pairs of points that are not on a common side. -/
private noncomputable def Fs (n : ℕ) : Finset (V n × V n) := univ.filter fun e => e.1 < e.2 ∧ ¬ cs e.1 e.2

private lemma mem_Fs {n : ℕ} {e : V n × V n} : e ∈ Fs n ↔ e.1 < e.2 ∧ ¬ cs e.1 e.2 := by simp [Fs]

private lemma cs_iff {n : ℕ} (p q : V n) : cs p q ↔ ∃ i, {p, q} ⊆ side n i := by
  simp [cs, insert_subset_iff, mem_side]

open Classical in
private lemma Fs_card (n : ℕ) :
    (Fs n).card = ((univ.powersetCard 2 : Finset (Finset (V n))).filter fun T => ∀ i, ¬ T ⊆ side n i).card := by
  refine card_bij (fun e _ => {e.1, e.2}) ?_ ?_ ?_
  · intro e he
    obtain ⟨h1, h2⟩ := mem_Fs.1 he
    rw [cs_iff, not_exists] at h2
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, card_pair h1.ne⟩, h2⟩
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h' e
    have h1 := (mem_Fs.1 h).1
    have h2 := (mem_Fs.1 h').1
    simp only at h1 h2 e
    have m1 : a ∈ ({c, d} : Finset (V n)) := e ▸ by simp
    have m2 : b ∈ ({c, d} : Finset (V n)) := e ▸ by simp
    simp only [mem_insert, mem_singleton] at m1 m2
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.lt_def] at *
    omega
  · intro T hT
    rw [mem_filter, mem_powersetCard, card_eq_two] at hT
    obtain ⟨⟨-, a, b, hab, rfl⟩, h⟩ := hT
    rcases lt_or_gt_of_ne hab with g | g
    · exact ⟨(a, b), mem_Fs.2 ⟨g, by rw [cs_iff, not_exists]; exact h⟩, rfl⟩
    · exact ⟨(b, a), mem_Fs.2 ⟨g, by rw [cs_iff, not_exists, pair_comm]; exact h⟩, pair_comm _ _⟩

private lemma ix_lt_val {n : ℕ} {p q : V n} (h : p < q) : ((ix p).1 : ℕ) < (ix q).1 ∨
    (((ix p).1 : ℕ) = (ix q).1 ∧ ((ix p).2 : ℕ) < (ix q).2) :=
  (ix_lt h).imp id fun h => ⟨congrArg Fin.val h.1, h.2⟩

private lemma on_val {n : ℕ} (i : Fin 4) (p : V n) : on i p ↔ ((ix p).1 : ℕ) = i ∨
    (((ix p).1 : ℕ) = (i + 1) % 4 ∧ ((ix p).2 : ℕ) = 0) := by
  unfold on
  rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.val_add]
  rfl

/-- Of four points in cyclic order, three lie on a common side exactly when the first and the third or the second and the
fourth do. -/
private lemma three_iff {n : ℕ} {a b c d : V n} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    (∀ i, (({a, b, c, d} : Finset (V n)) ∩ side n i).card < 3) ↔ ¬ cs a c ∧ ¬ cs b d := by
  classical
  have ne1 := h1.ne
  have ne2 := h2.ne
  have ne3 := h3.ne
  have ne4 := (h1.trans h2).ne
  have ne5 := (h2.trans h3).ne
  have ne6 := (h1.trans (h2.trans h3)).ne
  have three : ∀ {p q r : V n} {i : Fin 4}, p ≠ q → p ≠ r → q ≠ r → ({p, q, r} : Finset (V n)) ⊆ {a, b, c, d} →
      on i p → on i q → on i r → 3 ≤ (({a, b, c, d} : Finset (V n)) ∩ side n i).card := by
    intro p q r i g1 g2 g3 hs o1 o2 o3
    rw [← card_eq_three.2 ⟨p, q, r, g1, g2, g3, rfl⟩]
    refine card_le_card (subset_inter hs ?_)
    simp [insert_subset_iff, mem_side, o1, o2, o3]
  constructor
  · intro h
    constructor
    · rintro ⟨i, o1, o2⟩
      by_cases hb : on i b
      · exact absurd (h i) (not_lt.2 (three (p := a) (q := b) (r := c) ne1 ne4 ne2 (by intro; simp; tauto) o1 hb o2))
      · -- the side is the last one and `a` is the corner `0`
        have hd : on i d := by
          have q1 := ix_lt_val h1
          have q2 := ix_lt_val h2
          have q3 := ix_lt_val h3
          rw [on_val] at o1 o2 hb ⊢
          have i4 := i.2
          have d4 := (ix d).1.2
          omega
        exact absurd (h i) (not_lt.2 (three (p := a) (q := c) (r := d) ne4 ne6 ne3 (by intro; simp; tauto) o1 o2 hd))
    · rintro ⟨i, o1, o2⟩
      have hc : on i c := by
        have q1 := ix_lt_val h1
        have q2 := ix_lt_val h2
        have q3 := ix_lt_val h3
        rw [on_val] at o1 o2 ⊢
        have i4 := i.2
        have d4 := (ix d).1.2
        omega
      exact absurd (h i) (not_lt.2 (three (p := b) (q := c) (r := d) ne2 ne5 ne3 (by intro; simp; tauto) o1 hc o2))
  · rintro ⟨g1, g2⟩ i
    have c1 : ¬ (on i a ∧ on i c) := fun h => g1 ⟨i, h⟩
    have c2 : ¬ (on i b ∧ on i d) := fun h => g2 ⟨i, h⟩
    have : ({a, b, c, d} : Finset (V n)) ∩ side n i ⊆ {if on i a then a else c, if on i b then b else d} := by
      intro m hm
      rw [mem_inter, mem_side] at hm
      simp only [mem_insert, mem_singleton] at hm ⊢
      obtain ⟨rfl | rfl | rfl | rfl, o⟩ := hm
      · simp [o]
      · simp [o]
      · left; rw [if_neg fun h => c1 ⟨h, o⟩]
      · right; rw [if_neg fun h => c2 ⟨h, o⟩]
    have := (card_le_card this).trans card_le_two
    omega

open Classical in
/-- Interleaving pairs of chords correspond to sets of four points. -/
private lemma cross_card (n : ℕ) (P : Finset (V n × V n) → Prop)
    (hP : ∀ e ∈ Fs n, ∀ e' ∈ Fs n, e ≠ e' → (P {e, e'} ↔ (e.1 < e'.1 ∧ e'.1 < e.2 ∧ e.2 < e'.2) ∨
      (e'.1 < e.1 ∧ e.1 < e'.2 ∧ e'.2 < e.2))) :
    (((Fs n).powersetCard 2).filter P).card =
      ((univ.powersetCard 4 : Finset (Finset (V n))).filter fun T => ∀ i, (T ∩ side n i).card < 3).card := by
  -- every crossing set comes from four points in order
  have form : ∀ s ∈ ((Fs n).powersetCard 2).filter P, ∃ a b c d : V n, a < b ∧ b < c ∧ c < d ∧ ¬ cs a c ∧ ¬ cs b d ∧
      s = {(a, c), (b, d)} := by
    intro s hs
    rw [mem_filter, mem_powersetCard, card_eq_two] at hs
    obtain ⟨⟨hsub, e, e', hne, rfl⟩, hp⟩ := hs
    have he : e ∈ Fs n := hsub (by simp)
    have he' : e' ∈ Fs n := hsub (by simp)
    rcases (hP e he e' he' hne).1 hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨e.1, e'.1, e.2, e'.2, h1, h2, h3, (mem_Fs.1 he).2, (mem_Fs.1 he').2, rfl⟩
    · exact ⟨e'.1, e.1, e'.2, e.2, h1, h2, h3, (mem_Fs.1 he').2, (mem_Fs.1 he).2, pair_comm _ _⟩
  have ends : ∀ a b c d : V n, (({(a, c), (b, d)} : Finset (V n × V n)).biUnion fun e => {e.1, e.2}) = {a, b, c, d} := by
    intro a b c d
    ext m; simp; tauto
  have four : ∀ {a b c d : V n}, a < b → b < c → c < d → ({a, b, c, d} : Finset (V n)).card = 4 := by
    intro a b c d h1 h2 h3
    rw [card_insert_of_notMem, card_eq_three.2 ⟨b, c, d, h2.ne, (h2.trans h3).ne, h3.ne, rfl⟩]
    simp [h1.ne, (h1.trans h2).ne, (h1.trans (h2.trans h3)).ne]
  refine card_bij (fun s _ => s.biUnion fun e => {e.1, e.2}) ?_ ?_ ?_
  · intro s hs
    obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, rfl⟩ := form s hs
    rw [ends, mem_filter, mem_powersetCard]
    exact ⟨⟨subset_univ _, four h1 h2 h3⟩, (three_iff h1 h2 h3).2 ⟨h4, h5⟩⟩
  · intro s hs s' hs' e
    obtain ⟨a, b, c, d, h1, h2, h3, -, -, rfl⟩ := form s hs
    obtain ⟨a', b', c', d', h1', h2', h3', -, -, rfl⟩ := form s' hs'
    simp only [ends] at e
    have mono : ∀ {a b c d : V n}, a < b → b < c → c < d → StrictMono ![a, b, c, d] := by
      intro a b c d h1 h2 h3
      rw [Fin.strictMono_iff_lt_succ]
      intro i; fin_cases i
      · exact h1
      · exact h2
      · exact h3
    have u1 := orderEmbOfFin_unique (four h1 h2 h3) (f := ![a, b, c, d]) (by intro i; fin_cases i <;> simp) (mono h1 h2 h3)
    have u2 := orderEmbOfFin_unique (four h1 h2 h3) (f := ![a', b', c', d'])
      (by intro i; rw [e]; fin_cases i <;> simp) (mono h1' h2' h3')
    have u := u1.trans u2.symm
    have v0 : a = a' := congrFun u 0
    have v1 : b = b' := congrFun u 1
    have v2 : c = c' := congrFun u 2
    have v3 : d = d' := congrFun u 3
    rw [v0, v1, v2, v3]
  · intro T hT
    rw [mem_filter, mem_powersetCard] at hT
    obtain ⟨⟨-, hc⟩, h⟩ := hT
    let g := T.orderEmbOfFin hc
    have hT : T = {g 0, g 1, g 2, g 3} := by
      have := image_orderEmbOfFin_univ T hc
      ext m
      conv_lhs => rw [← this, mem_image]
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, -, rfl⟩
        fin_cases i
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
      · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, mem_univ _, rfl⟩
    have h1 : g 0 < g 1 := g.strictMono (by decide)
    have h2 : g 1 < g 2 := g.strictMono (by decide)
    have h3 : g 2 < g 3 := g.strictMono (by decide)
    rw [hT] at h
    obtain ⟨h4, h5⟩ := (three_iff h1 h2 h3).1 h
    have e1 : (g 0, g 2) ∈ Fs n := mem_Fs.2 ⟨h1.trans h2, h4⟩
    have e2 : (g 1, g 3) ∈ Fs n := mem_Fs.2 ⟨h2.trans h3, h5⟩
    have hne : (g 0, g 2) ≠ (g 1, g 3) := fun h => h1.ne (congrArg Prod.fst h)
    refine ⟨{(g 0, g 2), (g 1, g 3)}, ?_, ?_⟩
    · rw [mem_filter, mem_powersetCard]
      exact ⟨⟨by simp [insert_subset_iff, e1, e2], card_pair hne⟩, (hP _ e1 _ e2 hne).2 (.inl ⟨h1, h2, h3⟩)⟩
    · rw [ends]; exact hT.symm

/-- The final sum. -/
private lemma total (n A B : ℕ) (h1 : A + 4 * (n + 2).choose 2 = (4 * (n + 1)).choose 2)
    (h2 : B + 4 * ((n + 2).choose 3 * (3 * n + 2) + (n + 2).choose 4) = (4 * (n + 1)).choose 4) :
    ((1 + A + B : ℕ) : ℚ) = 17 / 2 * n ^ 4 + 19 * n ^ 3 + 43 / 2 * n ^ 2 + 14 * n + 4 := by
  have c2 : ∀ m : ℕ, ((m.choose 2 : ℕ) : ℚ) = m * (m - 1) / 2 := fun m => Nat.cast_choose_two ℚ m
  have c3 : ∀ m : ℕ, ((m.choose 3 : ℕ) : ℚ) = m * (m - 1) * (m - 2) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.choose_succ_succ' m 2]; push_cast; rw [ih, c2]; ring
  have c4 : ∀ m : ℕ, ((m.choose 4 : ℕ) : ℚ) = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.choose_succ_succ' m 3]; push_cast; rw [ih, c3]; ring
  have h1' := congrArg (fun m : ℕ => (m : ℚ)) h1
  have h2' := congrArg (fun m : ℕ => (m : ℚ)) h2
  simp only [Nat.cast_add, Nat.cast_mul, c2, c3, c4, Nat.cast_ofNat, Nat.cast_one] at h1' h2'
  push_cast
  linear_combination h1' + h2'

/-! ### General placements exist -/

private def Bd (p : E) : Prop := p ∈ Sq ∧ p ∉ In

/-- The segments between two points of `P`. -/
private def Segs (P : Set E) : Set (Set E) := {c | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ c = segment ℝ p q}

private def Good (P : Set E) : Prop := ∀ z ∈ In, ∀ c ∈ Segs P, ∀ d ∈ Segs P, ∀ e ∈ Segs P,
  z ∈ c → z ∈ d → z ∈ e → c = d ∨ c = e ∨ d = e

/-- The second end point of a segment is determined by the first one and an inner point. -/
private lemma other_end {p q r z : E} (hp : Bd p) (hq : Bd q) (hr : Bd r) (hz : z ∈ In) (h1 : p ≠ r) (h2 : q ≠ r)
    (z1 : z ∈ segment ℝ p r) (z2 : z ∈ segment ℝ q r) : q = p := by
  rw [seg_cr hp.1 hp.2 hr.1 hr.2 hz h1] at z1
  rw [seg_cr hq.1 hq.2 hr.1 hr.2 hz h2] at z2
  obtain ⟨t, t0, t1, rfl⟩ := between hq.1 hq.2 hr.1 hr.2 hz h2 z2
  have h := z1
  rw [cr_seg, cr_right, mul_zero, add_zero] at h
  have h3 : cr p r q = 0 := (mul_eq_zero.1 h).resolve_left (by linarith)
  exact (only_two hp.1 hp.2 hr.1 hr.2 hz hq.1 hq.2 h1 z1 h3).resolve_right h2

private lemma extend {P : Set E} (hP : P.Finite) (hB : ∀ p ∈ P, Bd p) (hG : Good P) :
    {p | Bd p ∧ ¬ Good (insert p P)}.Finite := by
  let W : Set E := ⋃ p ∈ P, ⋃ q ∈ P, ⋃ r ∈ P, ⋃ s ∈ P, {z | z ∈ In ∧ p ≠ q ∧ r ≠ s ∧ segment ℝ p q ≠ segment ℝ r s ∧
    z ∈ segment ℝ p q ∧ z ∈ segment ℝ r s}
  have hW : W.Finite := by
    refine hP.biUnion fun p hp => hP.biUnion fun q hq => hP.biUnion fun r hr => hP.biUnion fun s hs => ?_
    refine Set.Subsingleton.finite ?_
    rintro z ⟨hz, h1, h2, h3, z1, z2⟩ w ⟨hw, -, -, -, w1, w2⟩
    by_contra hzw
    rw [seg_cr (hB p hp).1 (hB p hp).2 (hB q hq).1 (hB q hq).2 hz h1] at z1
    rw [seg_cr (hB r hr).1 (hB r hr).2 (hB s hs).1 (hB s hs).2 hz h2] at z2
    rw [seg_cr (hB p hp).1 (hB p hp).2 (hB q hq).1 (hB q hq).2 hw h1] at w1
    rw [seg_cr (hB r hr).1 (hB r hr).2 (hB s hs).1 (hB s hs).2 hw h2] at w2
    rcases same_ends (hB p hp).1 (hB p hp).2 (hB q hq).1 (hB q hq).2 (hB r hr).1 (hB r hr).2 (hB s hs).1 (hB s hs).2
      hz hw hzw h1 h2 z1 z2 w1 w2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h3 rfl
    · exact h3 (segment_symm _ _ _)
  have hfin : (⋃ z ∈ W, ⋃ q ∈ P, {p | Bd p ∧ p ≠ q ∧ z ∈ In ∧ z ∈ segment ℝ p q}).Finite := by
    refine hW.biUnion fun z _ => hP.biUnion fun q hq => Set.Subsingleton.finite ?_
    rintro p ⟨hp, h1, hz, z1⟩ p' ⟨hp', h2, -, z2⟩
    exact (other_end hp hp' (hB q hq) hz h1 h2 z1 z2).symm
  refine hfin.subset ?_
  rintro p ⟨hp, hbad⟩
  -- a segment of the larger set is an old one or ends in `p`
  have kind : ∀ c ∈ Segs (insert p P), c ∈ Segs P ∨ ∃ q ∈ P, p ≠ q ∧ c = segment ℝ p q := by
    rintro c ⟨a, ha, b, hb, hab, rfl⟩
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact .inr ⟨b, hb, hab, rfl⟩
    · exact .inr ⟨a, ha, hab.symm, segment_symm _ _ _⟩
    · exact .inl ⟨a, ha, b, hb, hab, rfl⟩
  have two : ∀ {c d : Set E} {z : E}, z ∈ In → c ∈ Segs P → d ∈ Segs P → c ≠ d → z ∈ c → z ∈ d →
      (∃ q ∈ P, p ≠ q ∧ z ∈ segment ℝ p q) →
      p ∈ ⋃ z ∈ W, ⋃ q ∈ P, {p | Bd p ∧ p ≠ q ∧ z ∈ In ∧ z ∈ segment ℝ p q} := by
    rintro c d z hz ⟨a, ha, b, hb, hab, rfl⟩ ⟨a', ha', b', hb', hab', rfl⟩ hcd z1 z2 ⟨q, hq, hpq, z3⟩
    simp only [Set.mem_iUnion]
    refine ⟨z, ?_, q, hq, hp, hpq, hz, z3⟩
    simp only [W, Set.mem_iUnion]
    exact ⟨a, ha, b, hb, a', ha', b', hb', hz, hab, hab', hcd, z1, z2⟩
  have one : ∀ {c d : Set E} {z : E}, z ∈ In → (∃ q ∈ P, p ≠ q ∧ c = segment ℝ p q) →
      (∃ q ∈ P, p ≠ q ∧ d = segment ℝ p q) → z ∈ c → z ∈ d → c = d := by
    rintro c d z hz ⟨q, hq, h1, rfl⟩ ⟨q', hq', h2, rfl⟩ z1 z2
    rw [segment_symm] at z1 z2
    rw [other_end (hB q hq) (hB q' hq') hp hz h1.symm h2.symm z1 z2]
  unfold Good at hbad
  push Not at hbad
  obtain ⟨z, hz, c, hc, d, hd, e, he, z1, z2, z3, n1, n2, n3⟩ := hbad
  have loc : ∀ {c : Set E}, z ∈ c → (∃ q ∈ P, p ≠ q ∧ c = segment ℝ p q) → ∃ q ∈ P, p ≠ q ∧ z ∈ segment ℝ p q := by
    rintro c h ⟨q, hq, h1, rfl⟩; exact ⟨q, hq, h1, h⟩
  rcases kind c hc with c1 | c1 <;> rcases kind d hd with d1 | d1 <;> rcases kind e he with e1 | e1
  · rcases hG z hz c c1 d d1 e e1 z1 z2 z3 with h | h | h
    · exact absurd h n1
    · exact absurd h n2
    · exact absurd h n3
  · exact two hz c1 d1 n1 z1 z2 (loc z3 e1)
  · exact two hz c1 e1 n2 z1 z3 (loc z2 d1)
  · exact absurd (one hz d1 e1 z2 z3) n3
  · exact two hz d1 e1 n3 z2 z3 (loc z1 c1)
  · exact absurd (one hz c1 e1 z1 z3) n2
  · exact absurd (one hz c1 d1 z1 z2) n1
  · exact absurd (one hz c1 d1 z1 z2) n1

/-- The corners and the points with the parameters `T i` on side `i`. -/
private def Pts (T : Fin 4 → Finset ℝ) : Set E := Set.range corner ∪ ⋃ i, pr i '' (T i : Set ℝ)

private lemma corner_pr (i : Fin 4) : corner i = pr i 0 := by simp [pr]

private lemma Pts_finite (T : Fin 4 → Finset ℝ) : (Pts T).Finite :=
  (Set.finite_range _).union (Set.finite_iUnion fun i => (T i).finite_toSet.image _)

private lemma pr_inj (i : Fin 4) : Function.Injective (pr i) := by
  intro s t h
  fin_cases i <;> simpa [pr0, pr1, pr2, pr3] using h

private lemma good_corners : Good (Pts fun _ => ∅) := by
  have h : ∀ z ∈ In, ∀ c ∈ Segs (Pts fun _ => ∅), z ∈ c →
      c = segment ℝ (corner 0) (corner 2) ∨ c = segment ℝ (corner 1) (corner 3) := by
    rintro z hz c ⟨p, hp, q, hq, hpq, rfl⟩ hzc
    simp only [Pts, coe_empty, Set.image_empty, Set.iUnion_empty, Set.union_empty] at hp hq
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨j, rfl⟩ := hq
    rw [seg_iff] at hzc
    obtain ⟨t, t0, t1, rfl⟩ := hzc
    rw [mem_In] at hz
    fin_cases i <;> fin_cases j <;> simp [corner] at hz hpq ⊢
    all_goals first
      | (exfalso; linarith)
      | exact .inl (segment_symm _ _ _)
      | exact .inr (segment_symm _ _ _)
  intro z hz c hc d hd e he z1 z2 z3
  rcases h z hz c hc z1 with rfl | rfl <;> rcases h z hz d hd z2 with rfl | rfl <;>
    rcases h z hz e he z3 with rfl | rfl <;> simp

private lemma grow (T : Fin 4 → Finset ℝ) (hT : ∀ i, ∀ t ∈ T i, 0 < t ∧ t < 1) (hG : Good (Pts T)) (i : Fin 4) :
    ∃ T' : Fin 4 → Finset ℝ, (∀ i, ∀ t ∈ T' i, 0 < t ∧ t < 1) ∧ Good (Pts T') ∧ (T' i).card = (T i).card + 1 ∧
      ∀ j, j ≠ i → T' j = T j := by
  have hB : ∀ p ∈ Pts T, Bd p := by
    rintro p (⟨j, rfl⟩ | h)
    · rw [corner_pr]; exact pr_mem j le_rfl zero_le_one
    · obtain ⟨j, t, ht, rfl⟩ := Set.mem_iUnion.1 h
      have := hT j t ht
      exact pr_mem j this.1.le this.2.le
  have hbad := (extend (Pts_finite T) hB hG).preimage ((pr_inj i).injOn (s := pr i ⁻¹' _))
  obtain ⟨t, ht, ht'⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finite (hbad.union (T i).finite_toSet)
  rw [Set.mem_union, not_or] at ht'
  obtain ⟨h1, h2⟩ := ht'
  have hgood : Good (insert (pr i t) (Pts T)) := by
    by_contra h
    exact h1 ⟨pr_mem i ht.1.le ht.2.le, h⟩
  refine ⟨Function.update T i (insert t (T i)), ?_, ?_, ?_, fun j hj => Function.update_of_ne hj _ _⟩
  · intro j s hs
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, mem_insert] at hs
      rcases hs with rfl | hs
      · exact ht
      · exact hT j s hs
    · rw [Function.update_of_ne hj] at hs
      exact hT j s hs
  · have : Pts (Function.update T i (insert t (T i))) = insert (pr i t) (Pts T) := by
      ext p
      simp only [Pts, Set.mem_union, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_image, mem_coe]
      constructor
      · rintro (h | ⟨j, s, hs, rfl⟩)
        · exact .inr (.inl h)
        · rcases eq_or_ne j i with rfl | hj
          · rw [Function.update_self, mem_insert] at hs
            rcases hs with rfl | hs
            · exact .inl rfl
            · exact .inr (.inr ⟨j, s, hs, rfl⟩)
          · rw [Function.update_of_ne hj] at hs
            exact .inr (.inr ⟨j, s, hs, rfl⟩)
      · rintro (rfl | h | ⟨j, s, hs, rfl⟩)
        · exact .inr ⟨i, t, by rw [Function.update_self]; exact mem_insert_self _ _, rfl⟩
        · exact .inl h
        · refine .inr ⟨j, s, ?_, rfl⟩
          rcases eq_or_ne j i with rfl | hj
          · rw [Function.update_self]; exact mem_insert_of_mem hs
          · rwa [Function.update_of_ne hj]
    rwa [this]
  · rw [Function.update_self, card_insert_of_notMem (fun h => h2 (mem_coe.2 h))]

private lemma exists_sets (n : ℕ) : ∃ T : Fin 4 → Finset ℝ, (∀ i, ∀ t ∈ T i, 0 < t ∧ t < 1) ∧ Good (Pts T) ∧
    ∀ i, (T i).card = n := by
  induction n with
  | zero => exact ⟨fun _ => ∅, by simp, good_corners, by simp⟩
  | succ n ih =>
    obtain ⟨T, h1, h2, h3⟩ := ih
    obtain ⟨T0, a1, a2, a3, a4⟩ := grow T h1 h2 0
    obtain ⟨T1, b1, b2, b3, b4⟩ := grow T0 a1 a2 1
    obtain ⟨T2, c1, c2, c3, c4⟩ := grow T1 b1 b2 2
    obtain ⟨T3, d1, d2, d3, d4⟩ := grow T2 c1 c2 3
    refine ⟨T3, d1, d2, fun i => ?_⟩
    fin_cases i
    · change (T3 0).card = _
      rw [d4 0 (by decide), c4 0 (by decide), b4 0 (by decide), a3, h3]
    · change (T3 1).card = _
      rw [d4 1 (by decide), c4 1 (by decide), b3, a4 1 (by decide), h3]
    · change (T3 2).card = _
      rw [d4 2 (by decide), c3, b4 2 (by decide), a4 2 (by decide), h3]
    · change (T3 3).card = _
      rw [d3, c4 3 (by decide), b4 3 (by decide), a4 3 (by decide), h3]

private lemma exists_general (n : ℕ) : ∃ x : Fin 4 → Fin (n + 1) → ℝ, Placement x ∧ General x := by
  obtain ⟨T, h1, h2, h3⟩ := exists_sets n
  let g : ∀ i, Fin n ↪o ℝ := fun i => (T i).orderEmbOfFin (h3 i)
  have hg : ∀ i j, g i j ∈ T i := fun i j => orderEmbOfFin_mem _ _ _
  let x : Fin 4 → Fin (n + 1) → ℝ := fun i => Fin.cons 0 (g i)
  have hx : Placement x := by
    intro i
    refine ⟨rfl, ?_, fun j => ?_⟩
    · intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl _)
        | succ b => simpa [x] using (h1 i _ (hg i b)).1
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (Fin.not_lt_zero _)
        | succ b => simpa [x] using Fin.succ_lt_succ_iff.1 hab
    · induction j using Fin.cases with
      | zero => simp [x]
      | succ j => simpa [x] using (h1 i _ (hg i j)).2
  have hpt : ∀ p, point x p ∈ Pts T := by
    rintro ⟨i, j⟩
    induction j using Fin.cases with
    | zero => left; exact ⟨i, by simp [point, x]⟩
    | succ j => right; exact Set.mem_iUnion.2 ⟨i, g i j, hg i j, by simp [point, pr, x]⟩
  refine ⟨x, hx, ?_⟩
  have key : ∀ z ∈ In, ∀ c ∈ chords x, z ∈ c → c ∈ Segs (Pts T) := by
    rintro z hz c ⟨p, q, -, rfl⟩ hzc
    refine ⟨_, hpt p, _, hpt q, fun h => ?_, rfl⟩
    rw [h, segment_same, Set.mem_singleton_iff] at hzc
    have := (pr_mem q.1 (x_nonneg hx q.1 q.2) ((hx q.1).2.2 q.2).le).2
    exact this (by rw [hzc] at hz; exact hz)
  intro z hz c hc d hd e he z1 z2 z3
  exact h2 z hz c (key z hz c hc z1) d (key z hz d hd z2) e (key z hz e he z3) z1 z2 z3

/-! ### The theorem -/

private lemma sum_sq {a b : ℝ} (h : a * a - b * -b = 0) : a = 0 ∧ b = 0 := by
  constructor
  · nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  · nlinarith [mul_self_nonneg a, mul_self_nonneg b]

section
variable {n : ℕ} {x : Fin 4 → Fin (n + 1) → ℝ} (hx : Placement x)
include hx

private lemma zero_iff {r s m : V n} (hrs : r < s) (h : ¬ cs r s) (h0 : cr (pt x r) (pt x s) (pt x m) = 0) :
    m = r ∨ m = s := by
  by_contra hc
  have : (r < m ∧ m < s) ∨ (m < r ∨ s < m) := by
    simp only [Fin.lt_def, Fin.ext_iff] at *; omega
  rcases this with g | g
  · exact (sign_in hx g.1 g.2 h).ne h0
  · exact (sign_out hx hrs g h).ne' h0

private lemma both_zero {e e' : V n × V n} (he : e ∈ Fs n) (he' : e' ∈ Fs n)
    (h1 : cr (pt x e'.1) (pt x e'.2) (pt x e.1) = 0) (h2 : cr (pt x e'.1) (pt x e'.2) (pt x e.2) = 0) : e = e' := by
  obtain ⟨a1, a2⟩ := mem_Fs.1 he
  obtain ⟨b1, b2⟩ := mem_Fs.1 he'
  have c1 := zero_iff hx b1 b2 h1
  have c2 := zero_iff hx b1 b2 h2
  apply Prod.ext <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

private lemma chord_iff {e : V n × V n} (he : e ∈ Fs n) {z : E} (hz : z ∈ In) :
    z ∈ segment ℝ (pt x e.1) (pt x e.2) ↔ cr (pt x e.1) (pt x e.2) z = 0 :=
  seg_cr (pt_mem hx _).1 (pt_mem hx _).2 (pt_mem hx _).1 (pt_mem hx _).2 hz (pt_ne hx (mem_Fs.1 he).2)

omit hx in
private lemma pt_ix (p : Fin 4 × Fin (n + 1)) : pt x (finProdFinEquiv p) = point x p := by
  unfold pt ix; rw [Equiv.symm_apply_apply]

private lemma mem_region (z : E) : z ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) \ ⋃₀ chords x ↔
    z ∈ In ∧ ∀ e ∈ Fs n, fn (pt x e.1) (pt x e.2) z ≠ 0 := by
  constructor
  · rintro ⟨hz, hc⟩
    have hz' : z ∈ Sq := hz
    have hin : z ∈ In := by
      by_contra hn
      have side_mem : ∀ i : Fin 4, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → z = pr i s → False := by
        intro i s s0 s1 e
        apply hc
        have hne : ∀ i : Fin 4, i ≠ i + 1 := by decide
        refine ⟨_, ⟨(i, 0), (i + 1, 0), fun h => hne i (congrArg Prod.fst h), rfl⟩, ?_⟩
        rw [seg_iff]
        refine ⟨s, s0, s1, ?_⟩
        rw [e]
        simp [point, pr, (hx i).1, (hx (i + 1)).1]
      rw [mem_Sq] at hz'
      obtain ⟨h1, h2, h3, h4⟩ := hz'
      rw [mem_In] at hn
      have : z.2 = 0 ∨ z.1 = 1 ∨ z.2 = 1 ∨ z.1 = 0 := by
        by_contra hc'
        push Not at hc'
        exact hn ⟨lt_of_le_of_ne h1 hc'.2.2.2.symm, lt_of_le_of_ne h2 hc'.2.1, lt_of_le_of_ne h3 hc'.1.symm,
          lt_of_le_of_ne h4 hc'.2.2.1⟩
      rcases this with h | h | h | h
      · exact side_mem 0 z.1 h1 h2 (by rw [pr0]; exact Prod.ext rfl h)
      · exact side_mem 1 z.2 h3 h4 (by rw [pr1]; exact Prod.ext h rfl)
      · exact side_mem 2 (1 - z.1) (by linarith) (by linarith) (by rw [pr2]; exact Prod.ext (by simp) h)
      · exact side_mem 3 (1 - z.2) (by linarith) (by linarith) (by rw [pr3]; exact Prod.ext h (by simp))
    refine ⟨hin, fun e he h0 => hc ?_⟩
    rw [fn_apply] at h0
    exact ⟨_, ⟨ix e.1, ix e.2, fun h => (mem_Fs.1 he).1.ne (finProdFinEquiv.symm.injective h), rfl⟩,
      (chord_iff hx he hin).2 h0⟩
  · rintro ⟨hz, h⟩
    refine ⟨In_sub hz, ?_⟩
    rintro ⟨c, ⟨p, q, hpq, rfl⟩, hzc⟩
    have key : ∀ a b : V n, a < b → z ∈ segment ℝ (pt x a) (pt x b) → False := by
      intro a b hab hs
      by_cases hc : cs a b
      · rw [seg_iff] at hs
        obtain ⟨t, -, -, rfl⟩ := hs
        exact chord_out hx hc t hz
      · have he : (a, b) ∈ Fs n := mem_Fs.2 ⟨hab, hc⟩
        exact h _ he (by rw [fn_apply]; exact (chord_iff hx he hz).1 hs)
    rw [← pt_ix p, ← pt_ix q] at hzc
    rcases lt_or_gt_of_ne (finProdFinEquiv.injective.ne hpq) with g | g
    · exact key _ _ g hzc
    · exact key _ _ g (by rw [segment_symm]; exact hzc)

private lemma count_regions (hG : General x) :
    (regions x : ℚ) = 17 / 2 * n ^ 4 + 19 * n ^ 3 + 43 / 2 * n ^ 2 + 14 * n + 4 := by
  classical
  let f : V n × V n → E →ᵃ[ℝ] ℝ := fun e => fn (pt x e.1) (pt x e.2)
  have hf : ∀ e z, f e z = cr (pt x e.1) (pt x e.2) z := fun e z => fn_apply _ _ _
  have hcomp := components f In_convex In_open (Fs n) _ (mem_region hx)
  have hmid : ∀ e ∈ Fs n, ∀ z ∈ In, f e z = 0 → ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = (1 - t) • pt x e.1 + t • pt x e.2 := by
    intro e he z hz h0
    rw [hf] at h0
    exact between (pt_mem hx _).1 (pt_mem hx _).2 (pt_mem hx _).1 (pt_mem hx _).2 hz (pt_ne hx (mem_Fs.1 he).2) h0
  have hcount := count_Sg f In_convex In_open ⟨(1 / 2, 1 / 2), by rw [mem_In]; norm_num⟩ (Fs n) ?_ ?_ ?_
  · have hcr := cross_card n (fun s => ∃ z ∈ In, ∀ i ∈ s, f i z = 0) ?_
    · have h1 := card_two n
      have h2 := card_four n
      rw [← Fs_card] at h1
      rw [← hcr] at h2
      have h3 : regions x = _ := hcomp.trans hcount
      rw [h3]
      exact total n _ _ h1 h2
    · intro e he e' he' hne
      obtain ⟨a1, a2⟩ := mem_Fs.1 he
      obtain ⟨b1, b2⟩ := mem_Fs.1 he'
      rw [← meet_iff hx a1 b1 a2 b2 (fun h => hne (Prod.ext h.1 h.2))]
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, hf]
  · intro e he
    have h2 := (mem_Fs.1 he).2
    refine ⟨⟨_, chord_in hx h2 (t := 1 / 2) (by norm_num) (by norm_num), ?_⟩, ?_⟩
    · rw [hf, cr_seg, cr_left, cr_right]; ring
    · have hne := pt_ne hx h2
      refine ⟨(-((pt x e.2).2 - (pt x e.1).2), (pt x e.2).1 - (pt x e.1).1), ?_⟩
      simp only [f]
      rw [fn_linear]
      intro h
      simp only at h
      obtain ⟨e1, e2⟩ := sum_sq h
      exact hne (Prod.ext (by linarith) (by linarith))
  · intro e he e' he' hne z hz z1 z2
    obtain ⟨t, t0, t1, rfl⟩ := hmid e he z hz z1
    rw [hf, cr_seg] at z2
    set A := cr (pt x e'.1) (pt x e'.2) (pt x e.1)
    set B := cr (pt x e'.1) (pt x e'.2) (pt x e.2)
    have hAB : A ≠ B := by
      intro h
      have hA : A = 0 := by rw [← h] at z2; linarith
      exact hne (both_zero hx he he' hA (h.symm.trans hA))
    constructor
    · refine ⟨pt x e.2 - pt x e.1, ?_, ?_⟩
      · simp only [f]
        rw [fn_linear]
        simp only [Prod.fst_sub, Prod.snd_sub]; ring
      · simp only [f]
        rw [fn_linear]
        intro h
        apply hAB
        simp only [A, B, cr, Prod.fst_sub, Prod.snd_sub] at h ⊢
        linarith
    · intro w hw w1 w2
      obtain ⟨u, u0, u1, rfl⟩ := hmid e he w hw w1
      rw [hf, cr_seg] at w2
      have h3 : (u - t) * (B - A) = 0 := by linarith
      have h4 : u = t := by
        have := (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hAB.symm); linarith
      rw [h4]
  · intro e he e' he' e'' he'' h1 h2 h3 z hz z1 z2 z3
    rw [hf] at z1 z2 z3
    have mk : ∀ e ∈ Fs n, segment ℝ (pt x e.1) (pt x e.2) ∈ chords x := fun e he =>
      ⟨ix e.1, ix e.2, fun h => (mem_Fs.1 he).1.ne (finProdFinEquiv.symm.injective h), rfl⟩
    have eqs : ∀ e ∈ Fs n, ∀ e' ∈ Fs n, segment ℝ (pt x e.1) (pt x e.2) = segment ℝ (pt x e'.1) (pt x e'.2) → e = e' := by
      intro e he e' he' h
      have on0 : ∀ w ∈ segment ℝ (pt x e'.1) (pt x e'.2), cr (pt x e'.1) (pt x e'.2) w = 0 := by
        intro w hw
        obtain ⟨t, -, -, rfl⟩ := (seg_iff _ _ _).1 hw
        rw [cr_seg, cr_left, cr_right]; ring
      exact both_zero hx he he' (on0 _ (h ▸ left_mem_segment _ _ _)) (on0 _ (h ▸ right_mem_segment _ _ _))
    rcases hG z hz _ (mk e he) _ (mk e' he') _ (mk e'' he'') ((chord_iff hx he hz).2 z1) ((chord_iff hx he' hz).2 z2)
      ((chord_iff hx he'' hz).2 z3) with h | h | h
    · exact h1 (eqs _ he _ he' h)
    · exact h2 (eqs _ he _ he'' h)
    · exact h3 (eqs _ he' _ he'' h)
end

end OMA.P_oeis_a367121_c2

open OMA.S_oeis_a367121_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a367121_c2.main := by
  intro n
  exact ⟨OMA.P_oeis_a367121_c2.exists_general n, fun x hx hG => OMA.P_oeis_a367121_c2.count_regions hx hG⟩
