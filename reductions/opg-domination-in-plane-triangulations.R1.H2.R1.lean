import OMAReductions.R_opg_domination_in_plane_triangulations_R1

namespace OMA.R_opg_domination_in_plane_triangulations_R1_H2_R1

open OMA.S_opg_domination_in_plane_triangulations

/-- An induced graph without isolated vertices has a dominating set of at most half
its order: a maximal independent set and its complement both dominate. -/
private theorem half_dominates_on {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (hA : ∀ x ∈ A, ∃ y ∈ A, G.Adj x y) :
    ∃ D : Finset V, D ⊆ A ∧ 2 * D.card ≤ A.card ∧
      ∀ x ∈ A, x ∈ D ∨ ∃ y ∈ D, G.Adj y x := by
  classical
  let independent (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y
  let _ : DecidablePred independent := Classical.decPred independent
  let candidates := A.powerset.filter independent
  have mem_candidates (S : Finset V) : S ∈ candidates ↔ S ⊆ A ∧ independent S := by
    simp only [candidates, Finset.mem_filter, Finset.mem_powerset]
  have hn : candidates.Nonempty := ⟨∅, (mem_candidates _).mpr (by simp [independent])⟩
  obtain ⟨S, hS, hmax⟩ := candidates.exists_max_image Finset.card hn
  obtain ⟨hSA, hind⟩ := (mem_candidates S).mp hS
  have hdomS : ∀ x ∈ A, x ∈ S ∨ ∃ y ∈ S, G.Adj y x := by
    intro x hx
    by_cases hxs : x ∈ S
    · exact Or.inl hxs
    by_cases hnear : ∃ y ∈ S, G.Adj y x
    · exact Or.inr hnear
    have hAx : insert x S ⊆ A := Finset.insert_subset hx hSA
    have hnew : insert x S ∈ candidates := by
      refine (mem_candidates _).mpr ⟨hAx, ?_⟩
      intro y hy z hz hyz
      rcases Finset.mem_insert.mp hy with h | hyS
      · subst y
        rcases Finset.mem_insert.mp hz with h | hzS
        · subst z
          exact (G.ne_of_adj hyz) rfl
        · exact hnear ⟨z, hzS, hyz.symm⟩
      · rcases Finset.mem_insert.mp hz with h | hzS
        · subst z
          exact hnear ⟨y, hyS, hyz⟩
        · exact hind y hyS z hzS hyz
    have hcard := hmax (insert x S) hnew
    rw [Finset.card_insert_of_notMem hxs] at hcard
    omega
  by_cases hc : 2 * S.card ≤ A.card
  · exact ⟨S, hSA, hc, hdomS⟩
  refine ⟨A \ S, Finset.sdiff_subset, ?_, ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card hSA
    omega
  · intro x hx
    by_cases hxs : x ∈ S
    · obtain ⟨y, hy, hxy⟩ := hA x hx
      exact Or.inr ⟨y, Finset.mem_sdiff.mpr ⟨hy, fun hys => hind x hxs y hys hxy⟩, hxy.symm⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxs⟩)

/-- A center dominates its closed neighborhood. Outside that neighborhood, take
all isolated vertices and at most half of the other vertices. -/
private theorem center_bound {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (hbudget :
      let R : Set V := {w | w ≠ v ∧ ¬ G.Adj v w}
      Fintype.card V + 4 + 2 * {w ∈ R | ∀ u ∈ R, ¬ G.Adj w u}.ncard ≤
        2 * ((G.neighborSet v).ncard + 1)) :
    ∃ S : Finset V, IsDominatingSet G S ∧ 4 * S.card ≤ Fintype.card V := by
  classical
  let C := insert v (G.neighborFinset v)
  let R := Finset.univ \ C
  let I := R.filter fun x => ∀ y ∈ R, ¬ G.Adj x y
  have hR (x : V) : x ∈ R ↔ x ≠ v ∧ ¬ G.Adj v x := by
    simp [R, C, not_or]
  have hI : (I : Set V) = {w ∈ ({x | x ≠ v ∧ ¬ G.Adj v x} : Set V) |
      ∀ u ∈ ({x | x ≠ v ∧ ¬ G.Adj v x} : Set V), ¬ G.Adj w u} := by
    ext x
    simp only [Finset.mem_coe, I, Finset.mem_filter, Set.mem_ofPred_eq, hR, and_imp]
  have hIcard : (I : Set V).ncard = I.card := by simp
  dsimp only at hbudget
  rw [← hI, hIcard] at hbudget
  have hC : C.card = (G.neighborSet v).ncard + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v)]
    rw [SimpleGraph.neighborFinset_def, ← Set.ncard_eq_toFinset_card']
  have htotal : R.card + C.card = Fintype.card V := by
    simpa only [R, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
  have hIR : I ⊆ R := Finset.filter_subset _ _
  have hIRcard := Finset.card_sdiff_add_card_eq_card hIR
  have hA : ∀ x ∈ R \ I, ∃ y ∈ R \ I, G.Adj x y := by
    intro x hx
    obtain ⟨hxR, hxI⟩ := Finset.mem_sdiff.mp hx
    have hex : ¬ ∀ y ∈ R, ¬ G.Adj x y := fun h => hxI (Finset.mem_filter.mpr ⟨hxR, h⟩)
    push Not at hex
    obtain ⟨y, hyR, hxy⟩ := hex
    refine ⟨y, Finset.mem_sdiff.mpr ⟨hyR, ?_⟩, hxy⟩
    intro hyI
    exact (Finset.mem_filter.mp hyI).2 x hxR hxy.symm
  obtain ⟨D, _, hDcard, hDdom⟩ := half_dominates_on G (R \ I) hA
  refine ⟨insert v (I ∪ D), ?_, ?_⟩
  · intro x
    by_cases hxR : x ∈ R
    · by_cases hxI : x ∈ I
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left D hxI))
      · rcases hDdom x (Finset.mem_sdiff.mpr ⟨hxR, hxI⟩) with hxD | ⟨y, hy, hyx⟩
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right I hxD))
        · exact Or.inr ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_right I hy), hyx⟩
    · by_cases h : x = v
      · subst x
        exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr ⟨v, Finset.mem_insert_self _ _, by
          by_contra ha
          exact hxR ((hR x).mpr ⟨h, ha⟩)⟩
  · have hcard := Finset.card_insert_le v (I ∪ D)
    have hunion := Finset.card_union_le I D
    omega

/-- Triangulations in which every closed neighborhood is below the center-size threshold. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → IsTriangulation G → (∃ v, 7 ≤ (G.neighborSet v).ncard) →
    (∀ v, 2 * ((G.neighborSet v).ncard + 1) < Fintype.card V + 4) →
    ∃ S : Finset V, IsDominatingSet G S ∧ 4 * S.card ≤ Fintype.card V

/-- A large closed neighborhood exists, but each center has too many isolated
vertices outside its closed neighborhood to meet the center bound. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → IsTriangulation G → (∃ v, 7 ≤ (G.neighborSet v).ncard) →
    (∃ v, Fintype.card V + 4 ≤ 2 * ((G.neighborSet v).ncard + 1)) →
    (∀ v,
      let R : Set V := {w | w ≠ v ∧ ¬ G.Adj v w}
      2 * ((G.neighborSet v).ncard + 1) <
        Fintype.card V + 4 + 2 * {w ∈ R | ∀ u ∈ R, ¬ G.Adj w u}.ncard) →
    ∃ S : Finset V, IsDominatingSet G S ∧ 4 * S.card ≤ Fintype.card V

theorem main : H1 → H2 → OMA.R_opg_domination_in_plane_triangulations_R1.H2 := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro V _ G hn hg hdeg
  by_cases h : ∃ v,
      let R : Set V := {w | w ≠ v ∧ ¬ G.Adj v w}
      Fintype.card V + 4 + 2 * {w ∈ R | ∀ u ∈ R, ¬ G.Adj w u}.ncard ≤
        2 * ((G.neighborSet v).ncard + 1)
  · obtain ⟨v, hv⟩ := h
    exact center_bound G v hv
  · by_cases hlarge : ∃ v, Fintype.card V + 4 ≤ 2 * ((G.neighborSet v).ncard + 1)
    · refine h₂ V G ((le_max_right _ _).trans hn) hg hdeg hlarge (fun v => ?_)
      exact Nat.lt_of_not_ge (fun hv => h ⟨v, hv⟩)
    · exact h₁ V G ((le_max_left _ _).trans hn) hg hdeg
        (fun v => Nat.lt_of_not_ge (fun hv => hlarge ⟨v, hv⟩))

end OMA.R_opg_domination_in_plane_triangulations_R1_H2_R1
