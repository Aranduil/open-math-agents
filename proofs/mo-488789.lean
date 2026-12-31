import OMAStatements.S_mo_488789

namespace OMA.S_mo_488789

open Finset

-- Split the proper members at a largest one. The two filters are
-- supported on the block and its complement respectively.
private lemma bound (g : Finset ℕ) (F : Finset (Finset ℕ)) (hg : g.Nonempty)
    (m : ∀ x ∈ F, x.Nonempty ∧ x ⊆ g)
    (l : ∀ x ∈ F, ∀ y ∈ F, x ⊆ y ∨ y ⊆ x ∨ Disjoint x y) :
    F.card+1 ≤ 2*g.card := by
  induction h : g.card using Nat.strong_induction_on generalizing g F with
  | h n ih =>
    let P := F.erase g
    have u : F.card ≤ P.card+1 := by
      by_cases b : g ∈ F
      · rw [show P=F.erase g by rfl,card_erase_of_mem b];omega
      · simp [P,b]
    by_cases e : P.Nonempty
    · obtain ⟨s,a,b⟩ := exists_max_image P Finset.card e
      have hs : s ∈ F := mem_of_mem_erase a
      have t := Finset.ssubset_iff_subset_ne.mpr ⟨(m s hs).2,ne_of_mem_erase a⟩
      have ht := card_lt_card t
      have p := (m s hs).1.card_pos
      have c := card_sdiff_add_card_eq_card t.subset
      have recB (r : Finset ℕ) (hr : r.Nonempty) (v : r.card < n)
          (A : Finset (Finset ℕ)) (sub : A ⊆ F) (f : ∀ x ∈ A, x ⊆ r) :
          A.card+1 ≤ 2*r.card :=
        ih _ v r A hr (fun x hx => ⟨(m _ (sub hx)).1,f x hx⟩)
          (fun x hx y hy => l x (sub hx) y (sub hy)) rfl
      have i := recB s (m s hs).1 (by omega) (P.filter (· ⊆ s))
        ((filter_subset _ _).trans (erase_subset _ _)) (fun _ h => (mem_filter.mp h).2)
      have o := recB (g \ s) (sdiff_nonempty_of_card_lt_card ht) (by omega)
        (P.filter fun x => ¬ x ⊆ s) ((filter_subset _ _).trans (erase_subset _ _)) (by
          intro x hx
          obtain ⟨hx,d⟩ := mem_filter.mp hx
          have z := mem_of_mem_erase hx
          rcases l x z s hs with f|f|f
          · exact (d f).elim
          · exact (d (eq_of_subset_of_card_le f (b x hx)).ge).elim
          · exact fun _ h => mem_sdiff.mpr ⟨(m _ z).2 h,disjoint_left.mp f h⟩)
      have := card_filter_add_card_filter_not (s:=P) (fun x => x ⊆ s)
      omega
    have : P.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp e)
    have := hg.card_pos
    omega

private theorem edge_in_interval {a b : ℕ} {family : Finset (Finset ℕ)}
    (hf : NoncrossingBetween a b family) {s : Finset ℕ} (hs : s ∈ family) :
    s.Nonempty ∧ s ⊆ Ico a b := by
  obtain ⟨i, j, hai, hij, hjb, rfl⟩ := hf.1 s hs
  exact ⟨nonempty_Ico.mpr hij, Ico_subset_Ico hai hjb⟩

/-- Joining two recursively triangulated subpolygons adds exactly the closing edge. -/
private theorem merge_edges {a c b : ℕ} {left right : Finset (Finset ℕ)}
    (hac : a < c) (hcb : c < b) (hl : NoncrossingBetween a c left)
    (hr : NoncrossingBetween c b right) :
    NoncrossingBetween a b (insert (Ico a b) (left ∪ right)) ∧
    (insert (Ico a b) (left ∪ right)).card = left.card + right.card + 1 := by
  let root := Ico a b
  have hseparate {s t : Finset ℕ} (hs : s ∈ left) (ht : t ∈ right) : Disjoint s t :=
    disjoint_left.mpr fun _ h k => (mem_Ico.mp ((edge_in_interval hl hs).2 h)).2.not_ge
      (mem_Ico.mp ((edge_in_interval hr ht).2 k)).1
  have hbounded : ∀ s ∈ insert root (left ∪ right),
      ∃ i j : ℕ, a ≤ i ∧ i < j ∧ j ≤ b ∧ s = Ico i j := by
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact ⟨a, b, le_rfl, hac.trans hcb, le_rfl, rfl⟩
    rcases mem_union.mp hs with hs | hs
    · obtain ⟨i, j, hai, hij, hjc, heq⟩ := hl.1 s hs
      exact ⟨i, j, hai, hij, hjc.trans hcb.le, heq⟩
    · obtain ⟨i, j, hci, hij, hjb, heq⟩ := hr.1 s hs
      exact ⟨i, j, hac.le.trans hci, hij, hjb, heq⟩
  have hsubset {s : Finset ℕ} (hs : s ∈ insert root (left ∪ right)) : s ⊆ root := by
    obtain ⟨i, j, hai, _, hjb, rfl⟩ := hbounded s hs
    exact Ico_subset_Ico hai hjb
  have hlam : ∀ s ∈ insert root (left ∪ right), ∀ t ∈ insert root (left ∪ right), s ⊆ t ∨ t ⊆ s ∨ Disjoint s t := by
    intro s hs t ht
    rcases mem_insert.mp hs with rfl | hs'
    · exact Or.inr (Or.inl (hsubset ht))
    rcases mem_insert.mp ht with rfl | ht'
    · exact Or.inl (hsubset hs)
    rcases mem_union.mp hs' with hs' | hs' <;>
      rcases mem_union.mp ht' with ht' | ht'
    · exact hl.2 s hs' t ht'
    · exact Or.inr (Or.inr (hseparate hs' ht'))
    · exact Or.inr (Or.inr (hseparate ht' hs').symm)
    · exact hr.2 s hs' t ht'
  have hdisjoint : Disjoint left right := by
    refine disjoint_left.mpr fun s hs ht => ?_
    obtain ⟨x,hx⟩ := (edge_in_interval hl hs).1
    exact disjoint_left.mp (hseparate hs ht) hx hx
  have hroot : root ∉ left ∪ right := by
    intro hs
    rcases mem_union.mp hs with hs | hs
    · have hc : c ∈ root := mem_Ico.mpr ⟨hac.le, hcb⟩
      exact Nat.lt_irrefl c (mem_Ico.mp ((edge_in_interval hl hs).2 hc)).2
    · have ha : a ∈ root := mem_Ico.mpr ⟨le_rfl, hac.trans hcb⟩
      exact (Nat.not_le_of_lt hac) (mem_Ico.mp ((edge_in_interval hr hs).2 ha)).1
  exact ⟨⟨hbounded, hlam⟩, by
    rw [card_insert_of_notMem hroot, card_union_eq_card_add_card.mpr hdisjoint]⟩

private theorem draw_edges_spec {m : ℕ} (choices : SplitChoices m) (a b : Fin (m + 1))
    (hab : a.val < b.val) :
    NoncrossingBetween a.val b.val (drawEdges choices a b) ∧
    (drawEdges choices a b).card + 1 = 2 * (b.val - a.val) := by
  rw [drawEdges]
  split
  next h =>
    let c := splitVertex choices a b h
    have hac : a.val < c.val := by
      dsimp [c, splitVertex]
      omega
    have hcb : c.val < b.val := by
      dsimp [c, splitVertex]
      have hchoice := (choices a b).isLt
      omega
    have hl := draw_edges_spec choices a c hac
    have hr := draw_edges_spec choices c b hcb
    obtain ⟨hnoncrossing, hcard⟩ := merge_edges hac hcb hl.1 hr.1
    refine ⟨hnoncrossing, ?_⟩
    change (insert (Ico a.val b.val)
      (drawEdges choices a c ∪ drawEdges choices c b)).card + 1 = _
    rw [hcard]
    have hleft := hl.2
    have hright := hr.2
    omega
  next h =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      exact ⟨a.val, b.val, le_rfl, hab, le_rfl, mem_singleton.mp hs⟩
    · simp
    · rw [card_singleton]
      omega
termination_by b.val - a.val
decreasing_by all_goals omega

end OMA.S_mo_488789

open OMA.S_mo_488789 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_488789.main := by
  intro m hm
  constructor
  · intro edges hedges
    have hground : (Ico 0 m).Nonempty := nonempty_Ico.mpr (by omega)
    have hbound := bound (Ico 0 m) edges hground
      (fun _ hs => edge_in_interval hedges hs) hedges.2
    rw [Nat.card_Ico, Nat.sub_zero] at hbound
    omega
  · apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    rw [randomEdges, PMF.support_map]
    rintro _ ⟨choices, _, rfl⟩
    have hends : (0 : Fin (m + 1)).val < (Fin.last m).val := by
      change 0 < m
      omega
    obtain ⟨hnoncrossing, hcard⟩ := draw_edges_spec choices 0 (Fin.last m) hends
    change NoncrossingBetween 0 m (drawEdges choices 0 (Fin.last m)) at hnoncrossing
    change (drawEdges choices 0 (Fin.last m)).card + 1 = 2 * (m - 0) at hcard
    refine ⟨hnoncrossing, ?_⟩
    change (drawEdges choices 0 (Fin.last m)).card = 2 * (m + 1) - 3
    omega
