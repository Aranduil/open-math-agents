import OMAStatements.S_maximal_ef1_allocation_three_agents_conflict_graphs

/-!
# A strict expansion condition for minimal counterexamples to maximal EF1

Credit: @grosslynne397-ai
Credit: @JasonZhu314 for the Hall obstruction (LTS note, 2026-12-27 02:53 UTC)
Credit: @justinehler for the three-agent ordering lemmas adapted below to real valuations
Source: https://arxiv.org/abs/2506.14149
Source: https://lefttosolve.com/p/maximal-ef1-allocation-three-agents-conflict-graphs
Source: https://github.com/lefttosolve2/open-math-agents/pull/376575

Minimize the size of an independent set I violating strict expansion. Removing
the neighbors of any selection of demands from I proves the tripled Hall
condition. We can delete the demands and their matched triples, solve the
remainder, and reinstall the triples in envy order. The demand vertices
stay unassigned and see all three colors. This applies with zero valuations.

H1 asks for the small core through seven goods. H2 asks for the remaining
expanding cores. A cover of size k leaves fewer than 4k goods to check in
any minimal counterexample, regardless of the size of the input graph.
-/

namespace OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R3

open Finset OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs

-- Adapted from @justinehler, reduction R2.H2.R1, to nonnegative real weights.
private lemma fin3_cover (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin 3) :
    i = a ∨ i = b ∨ i = c := by
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have h : i.val = a.val ∨ i.val = b.val ∨ i.val = c.val := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private lemma fin3_dag_order (E : Fin 3 → Fin 3 → Prop)
    (h2 : ∀ i j, E i j → ¬ E j i)
    (h3 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → E i j → E j k → ¬ E k i) :
    ∃ p0 p1 p2 : Fin 3, p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧
      ¬ E p1 p0 ∧ ¬ E p2 p0 ∧ ¬ E p2 p1 := by
  by_cases h10 : E 1 0
  · by_cases h21 : E 2 1
    · have h02 : ¬ E 0 2 := h3 2 1 0 (by decide) (by decide) (by decide) h21 h10
      have h12 : ¬ E 1 2 := h2 2 1 h21
      by_cases h01 : E 0 1
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h02, h12, h2 0 1 h01⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, h12, h02, h01⟩
    · have h01 : ¬ E 0 1 := h2 1 0 h10
      by_cases h02 : E 0 2
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h01, h21, h2 0 2 h02⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h21, h01, h02⟩
  · by_cases h20 : E 2 0
    · by_cases h12 : E 1 2
      · have h01 : ¬ E 0 1 := h3 1 2 0 (by decide) (by decide) (by decide) h12 h20
        have h21 : ¬ E 2 1 := h2 1 2 h12
        by_cases h02 : E 0 2
        · exact ⟨1, 0, 2, by decide, by decide, by decide, h01, h21, h2 0 2 h02⟩
        · exact ⟨1, 2, 0, by decide, by decide, by decide, h21, h01, h02⟩
      · have h02 : ¬ E 0 2 := h2 2 0 h20
        by_cases h01 : E 0 1
        · exact ⟨2, 0, 1, by decide, by decide, by decide, h02, h12, h2 0 1 h01⟩
        · exact ⟨2, 1, 0, by decide, by decide, by decide, h12, h02, h01⟩
    · by_cases h21 : E 2 1
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h20, h10, h2 2 1 h21⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h10, h20, h21⟩

private lemma envy_cycle_elim_three {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℝ)
    (A : Fin 3 → Finset (Fin m)) (hAf : IsFeasible G A)
    (hAe : IsEF1 w A) :
    ∃ (p : Equiv.Perm (Fin 3)) (p0 p1 p2 : Fin 3),
      p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧
      IsFeasible G (fun i => A (p i)) ∧
      IsEF1 w (fun i => A (p i)) ∧
      (∀ i, ∑ h ∈ A (p p0), w i h ≤ ∑ h ∈ A (p i), w i h) ∧
      ∑ h ∈ A (p p1), w p2 h ≤ ∑ h ∈ A (p p2), w p2 h := by
  classical
  let Good : Finset (Equiv.Perm (Fin 3)) :=
    Finset.univ.filter (fun p => IsEF1 w (fun i => A (p i)))
  have hGne : Good.Nonempty := ⟨Equiv.refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAe⟩⟩
  obtain ⟨p, hpmem, hpmax⟩ :=
    Finset.exists_max_image Good (fun p => ∑ i : Fin 3, ∑ h ∈ A (p i), w i h) hGne
  have hpEF1 : IsEF1 w (fun i => A (p i)) := (Finset.mem_filter.mp hpmem).2
  let B : Fin 3 → Finset (Fin m) := fun i => A (p i)
  have hgood_of_ge : ∀ q : Equiv.Perm (Fin 3),
      (∀ i, ∑ h ∈ B i, w i h ≤ ∑ h ∈ B (q i), w i h) → q.trans p ∈ Good := by
    intro q hge
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i j
    rcases hpEF1 i (q j) with he | ⟨g, hg, hle⟩
    · exact Or.inl he
    · exact Or.inr ⟨g, hg, hle.trans (hge i)⟩
  let E (i j : Fin 3) : Prop := ∑ h ∈ B i, w i h < ∑ h ∈ B j, w i h
  have hno2 : ∀ i j, E i j → ¬ E j i := by
    intro i j hij hji
    let q : Equiv.Perm (Fin 3) := Equiv.swap i j
    have hge : ∀ r, ∑ h ∈ B r, w r h ≤ ∑ h ∈ B (q r), w r h := by
      intro r
      by_cases hri : r = i
      · subst hri; simp only [q, Equiv.swap_apply_left]; exact hij.le
      · by_cases hrj : r = j
        · subst hrj; simp only [q, Equiv.swap_apply_right]; exact hji.le
        · simp only [q, Equiv.swap_apply_of_ne_of_ne hri hrj]; exact le_rfl
    have hle := hpmax (q.trans p) (hgood_of_ge q hge)
    have hlt : ∑ r : Fin 3, ∑ h ∈ B r, w r h < ∑ r : Fin 3, ∑ h ∈ B (q r), w r h :=
      Finset.sum_lt_sum (fun r _ => hge r) ⟨i, Finset.mem_univ _, by simp only [q, Equiv.swap_apply_left]; exact hij⟩
    exact not_le_of_gt hlt hle
  have hno3 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → E i j → E j k → ¬ E k i := by
    intro i j k hij hjk hik hEij hEjk hEki
    let q : Equiv.Perm (Fin 3) := (Equiv.swap j k).trans (Equiv.swap i j)
    have hqi : q i = j := by
      simp only [q, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left]
    have hqj : q j = k := by
      simp only [q, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
    have hqk : q k = i := by
      simp only [q, Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
    have hcov : ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := fin3_cover i j k hij hik hjk
    have hge : ∀ r, ∑ h ∈ B r, w r h ≤ ∑ h ∈ B (q r), w r h := by
      intro r
      rcases hcov r with rfl | rfl | rfl
      · rw [hqi]; exact hEij.le
      · rw [hqj]; exact hEjk.le
      · rw [hqk]; exact hEki.le
    have hle := hpmax (q.trans p) (hgood_of_ge q hge)
    have hlt : ∑ r : Fin 3, ∑ h ∈ B r, w r h < ∑ r : Fin 3, ∑ h ∈ B (q r), w r h :=
      Finset.sum_lt_sum (fun r _ => hge r) ⟨i, Finset.mem_univ _, by rw [hqi]; exact hEij⟩
    exact not_le_of_gt hlt hle
  obtain ⟨p0, p1, p2, h01, h02, h12, h10, h20, h21⟩ := fin3_dag_order E hno2 hno3
  have hcov : ∀ i : Fin 3, i = p0 ∨ i = p1 ∨ i = p2 := fin3_cover p0 p1 p2 h01 h02 h12
  refine ⟨p, p0, p1, p2, h01, h02, h12,
    ⟨fun i j hij => hAf.1 _ _ (p.injective.ne hij), fun i => hAf.2 (p i)⟩, hpEF1, ?_, ?_⟩
  · intro i
    rcases hcov i with rfl | rfl | rfl
    · exact le_rfl
    · exact le_of_not_gt h10
    · exact le_of_not_gt h20
  · exact le_of_not_gt h21


variable {m : ℕ} {G : SimpleGraph (Fin m)} {w : Fin 3 → Fin m → ℝ}
  {A : Fin 3 → Finset (Fin m)}

-- First maximize the first agent's packet, then the second agent's among the two left.
private lemma choose_packets (v : Fin 3 → Fin 3 → ℝ) (x y : Fin 3) (hxy : x ≠ y) :
    ∃ q : Equiv.Perm (Fin 3), (∀ j, v x (q j) ≤ v x (q x)) ∧
      (∀ j, j ≠ x → v y (q j) ≤ v y (q y)) := by
  classical
  obtain ⟨b, _, best⟩ := exists_max_image univ (v x) univ_nonempty
  let F := univ.filter (fun p : Equiv.Perm (Fin 3) => p x = b)
  have ne : F.Nonempty := ⟨Equiv.swap x b, by simp [F]⟩
  obtain ⟨q, hq, best'⟩ := exists_max_image F (fun p => v y (p y)) ne
  have eq := (mem_filter.mp hq).2
  refine ⟨q, fun j => by rw [eq]; exact best (q j) (mem_univ _), ?_⟩
  intro j hj
  have move : (Equiv.swap y j).trans q ∈ F := by
    simp [F, Equiv.swap_apply_of_ne_of_ne hxy hj.symm, eq]
  simpa using best' _ move

/-- Add a round of disjoint singleton or empty packets. No conflicts with
the previously packed items are allowed. Packets may conflict with each other. -/
theorem attach (hw : ∀ i g, 0 ≤ w i g) (ha : IsFeasible G A) (he : IsEF1 w A)
    (U : Fin 3 → Finset (Fin m)) (one : ∀ i, (U i).card ≤ 1)
    (dis : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (sep : ∀ i, ∀ u ∈ A i, ∀ j, ∀ v ∈ U j, u ≠ v ∧ ¬ G.Adj u v) :
    ∃ p q : Equiv.Perm (Fin 3), IsFeasible G (fun i => A (p i) ∪ U (q i)) ∧
      IsEF1 w (fun i => A (p i) ∪ U (q i)) := by
  obtain ⟨p,x,y,z,hxy,hxz,hyz,hp,ef,first,last⟩ :=
    envy_cycle_elim_three G w A ha he
  obtain ⟨q,fst,snd⟩ := choose_packets (fun i j => ∑ u ∈ U j, w i u) x y hxy
  have dj (i j) : Disjoint (A (p i)) (U (q j)) :=
    disjoint_left.mpr (fun _ hu hv => (sep _ _ hu _ _ hv).1 rfl)
  refine ⟨p,q,⟨?_,?_⟩,?_⟩
  · intro i j hij
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hp.1 _ _ hij,dj i j⟩,⟨(dj j i).symm,dis _ _ (q.injective.ne hij)⟩⟩
  · intro i u hu v hv h
    rcases mem_union.mp hu with h₁ | h₁ <;> rcases mem_union.mp hv with h₂ | h₂
    · exact hp.2 _ _ h₁ _ h₂ h
    · exact (sep _ _ h₁ _ _ h₂).2 h
    · exact (sep _ _ h₂ _ _ h₁).2 h.symm
    · exact h.ne (card_le_one.mp (one _) _ h₁ _ h₂)
  intro i j
  dsimp only
  have more : (∑ u ∈ A (p i), w i u) ≤ ∑ u ∈ A (p i) ∪ U (q i), w i u :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun u _ _ => hw i u)
  rcases (U (q j)).eq_empty_or_nonempty with e | ⟨a,ha'⟩
  · rw [e,union_empty]
    rcases ef i j with h | ⟨g,hg,lt⟩
    · exact .inl h
    · exact .inr ⟨g,hg,lt.trans more⟩
  right
  have sing : U (q j) = {a} :=
    eq_singleton_iff_unique_mem.mpr ⟨ha',fun _ h => card_le_one.mp (one _) _ h _ ha'⟩
  have fresh : a ∉ A (p j) := fun h => disjoint_left.mp (dj j j) h ha'
  have take : ∃ g ∈ A (p j) ∪ U (q j),
      ∑ u ∈ (A (p j) ∪ U (q j)).erase g, w i u ≤ ∑ u ∈ A (p i) ∪ U (q i), w i u
      := by
    by_cases old : ∑ u ∈ A (p j), w i u ≤ ∑ u ∈ A (p i), w i u
    · refine ⟨a,mem_union_right _ ha',?_⟩
      simpa [sing, union_comm, fresh] using old.trans more
    have packet : ∑ u ∈ U (q j), w i u ≤ ∑ u ∈ U (q i), w i u := by
      have nj : j ≠ x := fun hj => old (hj.symm ▸ first i)
      rcases fin3_cover x y z hxy hxz hyz i with hi | hi | hi
      · subst i; exact fst j
      · subst i; exact snd j nj
      · subst i
        rcases fin3_cover x y z hxy hxz hyz j with hj | hj | hj
        · exact (nj hj).elim
        · subst j; exact (old last).elim
        · subst j; exact le_rfl
    rcases ef i j with e | ⟨g,hg,lt⟩
    · exact (old (by change A (p j) = ∅ at e; rw [e,sum_empty]; exact sum_nonneg (fun u _ => hw i u))).elim
    have out : g ∉ U (q j) := fun h => disjoint_left.mp (dj j j) hg h
    refine ⟨g,mem_union_left _ hg,?_⟩
    have split : (A (p j) ∪ U (q j)).erase g = (A (p j)).erase g ∪ U (q j) := by
      ext t
      by_cases e : t = g
      · simp [e,out]
      · simp [e]
    rw [split,sum_union (disjoint_of_subset_left (erase_subset _ _) (dj j j)),sum_union (dj i i)]
    exact add_le_add lt packet
  exact take


/-- A minimal nonempty violation of strict expansion has enough distinct
neighbors in C to meet three copies of every outside demand vertex. -/
theorem triples (s I : Finset (Fin m)) (N : Finset (Fin m) → Finset (Fin m))
    (hn : ∀ X u, u ∈ N X ↔ u ∈ s ∧ ∃ g ∈ X, G.Adj u g)
    (hi : I.Nonempty) (dense : 3 * (N I).card ≤ I.card) :
    ∃ C ⊆ I, C.Nonempty ∧
      ∃ f : ↥(N C) × Fin 3 → Fin m, Function.Injective f ∧
        ∀ p, f p ∈ C ∧ G.Adj p.1.val (f p) := by
  classical
  let W := I.powerset.filter (fun X => X.Nonempty ∧ 3 * (N X).card ≤ X.card)
  have ne : W.Nonempty := ⟨I,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hi,dense⟩⟩
  obtain ⟨C,hC,opt⟩ := exists_min_image W Finset.card ne
  obtain ⟨sub,cn,big⟩ := mem_filter.mp hC
  refine ⟨C,mem_powerset.mp sub,cn,?_⟩
  let t (p : ↥(N C) × Fin 3) := C.filter (fun g => G.Adj p.1.val g)
  have hall (D : Finset (↥(N C) × Fin 3)) : D.card ≤ (D.biUnion t).card := by
    let Y := D.image (fun p => p.1.val)
    let U := D.biUnion t
    have yu : Y ⊆ N C := image_subset_iff.mpr (fun p _ => p.1.property)
    have us : U ⊆ C := by
      intro g hg
      obtain ⟨p,_,hp⟩ := mem_biUnion.mp hg
      exact (mem_filter.mp hp).1
    have mult : D.card ≤ 3 * Y.card := by
      let e : ↥(N C) × Fin 3 → Fin m × Fin 3 := fun p => (p.1.val,p.2)
      have inj : Function.Injective e := by
        intro a b he
        exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun d : Fin m × Fin 3 => d.2) he)
      have sb : D.image e ⊆ Y ×ˢ (univ : Finset (Fin 3)) :=
        image_subset_iff.mpr (fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp,mem_univ _⟩)
      simpa [card_image_of_injective _ inj, Nat.mul_comm] using card_le_card sb
    have rem : N (C \ U) ⊆ N C \ Y := by
      intro u hu
      obtain ⟨hs,g,hg,ad⟩ := (hn _ _).mp hu
      obtain ⟨gc,go⟩ := mem_sdiff.mp hg
      refine mem_sdiff.mpr ⟨(hn _ _).mpr ⟨hs,g,gc,ad⟩,?_⟩
      intro uy
      obtain ⟨p,hp,hp'⟩ := mem_image.mp uy
      exact go (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨gc,by rw [hp']; exact ad⟩⟩)
    have size := card_le_card rem
    rw [card_sdiff_of_subset yu] at size
    have cut := card_sdiff_of_subset us
    have left := card_le_card yu
    change D.card ≤ U.card
    by_contra! h
    have small : C \ U ∈ W := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp sub)),
        card_pos.mp (by omega),by omega⟩
    have eq : C \ U = C := eq_of_subset_of_card_le sdiff_subset (opt _ small)
    rw [eq] at size
    omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,inj,fun p => mem_filter.mp (hf p)⟩


/-- Restore matched triples, one per center. The new picks never mix two
different rounds in a comparison: each round starts with a fresh ordering. -/
theorem restore (hw : ∀ i g, 0 ≤ w i g)
    (s C H : Finset (Fin m)) (cs : C ⊆ s)
    (ind : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v)
    (hn : ∀ u, u ∈ H ↔ u ∈ s ∧ ∃ g ∈ C, G.Adj u g) (ne : H.Nonempty)
    (f : ↥H × Fin 3 → Fin m) (inj : Function.Injective f)
    (hf : ∀ p, f p ∈ C ∧ G.Adj p.1.val (f p))
    (ih : ∀ t ⊂ s, ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ t) ∧ ∀ u ∈ t, (∀ i, u ∉ A i) → ∀ i, ∃ g ∈ A i, G.Adj u g) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ ∀ u ∈ s, (∀ i, u ∉ A i) → ∀ i, ∃ g ∈ A i, G.Adj u g := by
  classical
  let T := s.filter (fun u => u ∉ H ∧ ∀ a, u ≠ f a)
  have lt : T ⊂ s := by
    refine ⟨filter_subset _ _,?_⟩
    intro sub
    obtain ⟨h,hh⟩ := ne
    exact (mem_filter.mp (sub ((hn h).mp hh).1)).2.1 hh
  have aux (X : Finset ↥H) :
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
        (∀ i, ∀ u ∈ A i, u ∈ T ∨ ∃ h ∈ X, ∃ j, u = f (h,j)) ∧
        (∀ u ∈ T, (∀ i, u ∉ A i) → ∀ i, ∃ g ∈ A i, G.Adj u g) ∧
        ∀ h ∈ X, (∀ j, ∃ i, f (h,j) ∈ A i) ∧ ∀ i, ∃ g ∈ A i, G.Adj h.val g := by
    induction X using Finset.induction_on with
    | empty =>
      obtain ⟨A,ha,ef,sub,done⟩ := ih T lt
      exact ⟨A,ha,ef,fun i _ hu => .inl (sub i hu),done,by simp⟩
    | @insert h X hx prev =>
      obtain ⟨A,ha,ef,sub,done,old⟩ := prev
      let U (i : Fin 3) := ({f (h,i)} : Finset (Fin m))
      have sep (i u) (hu : u ∈ A i) (j v) (hv : v ∈ U j) : u ≠ v ∧ ¬ G.Adj u v := by
        obtain rfl : v = f (h,j) := mem_singleton.mp hv
        rcases sub i u hu with ht | ⟨b,hb,l,rfl⟩
        · obtain ⟨hs,nh,dist⟩ := mem_filter.mp ht
          exact ⟨dist _,fun he => nh ((hn _).mpr ⟨hs,_,(hf _).1,he⟩)⟩
        · refine ⟨?_,ind _ (hf _).1 _ (hf _).1⟩
          intro eq
          have e : b = h := congrArg Prod.fst (inj eq)
          exact hx (e ▸ hb)
      have dis (i j : Fin 3) (e : i ≠ j) : Disjoint (U i) (U j) := by
        have neq : f (h,i) ≠ f (h,j) := fun he => e (congrArg Prod.snd (inj he))
        simpa [U] using neq
      obtain ⟨p,q,ok,fair⟩ := attach hw ha ef U (by simp [U]) dis sep
      have keep (k u) (hu : u ∈ A k) : u ∈ A (p (p.symm k)) ∪ U (q (p.symm k)) :=
        mem_union_left _ (by simpa)
      refine ⟨_,ok,fair,?_,?_,?_⟩
      · intro i u hu
        rcases mem_union.mp hu with ho | hn'
        · rcases sub _ _ ho with ht | ⟨b,hb,l,rfl⟩
          · exact .inl ht
          · exact .inr ⟨b,mem_insert_of_mem hb,l,rfl⟩
        · exact .inr ⟨h,mem_insert_self _ _,q i,mem_singleton.mp hn'⟩
      · intro u hu fresh i
        obtain ⟨g,hg,adj⟩ := done u hu (fun k h' => fresh _ (keep k u h')) (p i)
        exact ⟨g,mem_union_left _ hg,adj⟩
      · intro b hb
        rcases mem_insert.mp hb with rfl | ho
        · constructor
          · intro j
            exact ⟨q.symm j,mem_union_right _ (by simp [U])⟩
          · intro i
            exact ⟨_,mem_union_right _ (mem_singleton_self _),(hf (b,q i)).2⟩
        obtain ⟨packed,block⟩ := old b ho
        constructor
        · intro j
          obtain ⟨k,hk⟩ := packed j
          exact ⟨_,keep k _ hk⟩
        · intro i
          obtain ⟨g,hg,adj⟩ := block (p i)
          exact ⟨g,mem_union_left _ hg,adj⟩
  obtain ⟨B,hb,ef,sub,done,old⟩ := aux univ
  refine ⟨B,hb,ef,?_,?_⟩
  · intro i u hu
    rcases sub _ u hu with ht | ⟨_,_,_,rfl⟩
    · exact (mem_filter.mp ht).1
    · exact cs (hf _).1
  · intro u hu fresh
    by_cases h : u ∈ H
    · exact (old ⟨u,h⟩ (mem_univ _)).2
    have out : ∀ a, u ≠ f a := by
      rintro ⟨b,l⟩ rfl
      obtain ⟨k,hk⟩ := (old b (mem_univ _)).1 l
      exact fresh k hk
    exact done u (mem_filter.mpr ⟨hu,h,out⟩) fresh


private lemma isolated (hw : ∀ i g, 0 ≤ w i g)
    (s : Finset (Fin m)) (x : Fin m) (hx : x ∈ s) (free : ∀ u ∈ s, ¬ G.Adj u x)
    (prev : ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s.erase x) ∧
        ∀ u ∈ s.erase x, (∀ i, u ∉ A i) → ∀ i, ∃ g ∈ A i, G.Adj u g) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ ∀ u ∈ s, (∀ i, u ∉ A i) → ∀ i, ∃ g ∈ A i, G.Adj u g := by
  obtain ⟨A,ha,ef,sub,done⟩ := prev
  let U (i : Fin 3) := if i = 0 then ({x} : Finset (Fin m)) else ∅
  have dis (i j) (e : i ≠ j) : Disjoint (U i) (U j) := by
    by_cases hi : i = 0
    · subst i; simp [U,Ne.symm e]
    · simp [U,hi]
  have same (i u) (hu : u ∈ U i) : u = x := by
    unfold U at hu
    split at hu
    · exact mem_singleton.mp hu
    · exact (notMem_empty _ hu).elim
  have sep (i u) (hu : u ∈ A i) (j v) (hv : v ∈ U j) : u ≠ v ∧ ¬ G.Adj u v := by
    rw [same j v hv]
    obtain ⟨ne,hs⟩ := mem_erase.mp (sub i hu)
    exact ⟨ne,free _ hs⟩
  obtain ⟨p,q,ok,fair⟩ := attach hw ha ef U (by intro i; unfold U; split <;> simp) dis sep
  refine ⟨_,ok,fair,?_,?_⟩
  · intro i u hu
    rcases mem_union.mp hu with h | h
    · exact (mem_erase.mp (sub _ h)).2
    · exact (same _ _ h).symm ▸ hx
  · intro u hu fresh i
    have ne : u ≠ x := by
      rintro rfl
      exact fresh (q.symm 0) (mem_union_right _ (by simp [U]))
    have out (k) : u ∉ A k := fun h =>
      fresh (p.symm k) (mem_union_left _ (by simpa using h))
    obtain ⟨g,hg,adj⟩ := done u (mem_erase.mpr ⟨ne,hu⟩) out (p i)
    exact ⟨g,mem_union_left _ hg,adj⟩


/-- A vertex cover of size k gives fewer than 4k goods in a nonempty core. -/
theorem cover_bound {s : Finset (Fin m)} (ne : s.Nonempty)
    (expansion : ∀ I ⊆ s, I.Nonempty → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      ∀ J : Finset (Fin m), (∀ u, u ∈ J ↔ u ∈ s ∧ ∃ g ∈ I, G.Adj u g) →
        I.card < 3 * J.card)
    (K : Finset (Fin m))
    (cover : ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → u ∈ K ∨ v ∈ K) :
    s.card < 4 * K.card := by
  classical
  have size : s.card ≤ (s \ K).card + K.card := by
    have h := card_union_le (s \ K) K
    refine (card_le_card (show s ⊆ (s \ K) ∪ K from ?_)).trans h
    intro u hu
    by_cases e : u ∈ K
    · exact mem_union_right _ e
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,e⟩)
  by_cases left : (s \ K).Nonempty
  · let J := s.filter (fun u => ∃ g ∈ s \ K, G.Adj u g)
    have ind (u) (hu : u ∈ s \ K) (v) (hv : v ∈ s \ K) : ¬ G.Adj u v := by
      obtain ⟨us,uo⟩ := mem_sdiff.mp hu
      obtain ⟨vs,vo⟩ := mem_sdiff.mp hv
      exact fun e => (cover _ us _ vs e).elim uo vo
    have jk : J ⊆ K := by
      intro u hu
      obtain ⟨us,v,hv,e⟩ := mem_filter.mp hu
      obtain ⟨vs,vo⟩ := mem_sdiff.mp hv
      exact (cover _ us _ vs e).resolve_right vo
    have lt := expansion _ sdiff_subset left ind J (fun _ => mem_filter)
    have le := card_le_card jk
    omega
  · have h := not_nonempty_iff_eq_empty.mp left
    rw [h,card_empty] at size
    have := card_pos.mpr ne
    omega

/-- Finite small-instance question, with arbitrary nonnegative real weights. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℝ),
    (∀ i g, 0 ≤ w i g) → ∀ s : Finset (Fin m), s.card ≤ 7 →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ ∀ u ∈ s, (∀ i, u ∉ A i) → ∀ i, ∃ g ∈ A i, G.Adj u g

/-- Large cores have strict expansion and no cover of size ≤ one quarter. -/
def H2 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℝ),
    (∀ i g, 0 ≤ w i g) → ∀ s : Finset (Fin m), 8 ≤ s.card →
    (∀ I ⊆ s, I.Nonempty → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      ∀ J : Finset (Fin m), (∀ u, u ∈ J ↔ u ∈ s ∧ ∃ g ∈ I, G.Adj u g) →
        I.card < 3 * J.card) →
    (∀ K : Finset (Fin m), (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → u ∈ K ∨ v ∈ K) →
        s.card < 4 * K.card) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ s) ∧ ∀ u ∈ s, (∀ i, u ∉ A i) → ∀ i, ∃ g ∈ A i, G.Adj u g

/-- The expansion cut holds locally: only the induced cores of the starting
set need to be solved. In particular it respects hereditary graph classes. -/
theorem from_cores (hw : ∀ i g, 0 ≤ w i g) (t : Finset (Fin m))
    (core : ∀ s ⊆ t, s.Nonempty →
      (∀ I ⊆ s, I.Nonempty → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
        ∀ J : Finset (Fin m), (∀ u, u ∈ J ↔ u ∈ s ∧ ∃ g ∈ I, G.Adj u g) →
          I.card < 3 * J.card) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
        (∀ i, A i ⊆ s) ∧ ∀ u ∈ s, (∀ i, u ∉ A i) → ∀ i, ∃ g ∈ A i, G.Adj u g) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ t) ∧ ∀ u ∈ t, (∀ i, u ∉ A i) → ∀ i, ∃ g ∈ A i, G.Adj u g := by
  classical
  induction t using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => ∅,⟨by simp,by simp⟩,fun _ _ => .inl rfl,by simp,by simp⟩
    have smaller (t) (lt : t ⊂ s) := ih t lt
      (fun r h => core r (h.trans lt.1))
    by_contra bad
    have fails := mt (core s Subset.rfl ne) bad
    push Not at fails
    obtain ⟨I,sub,ine,ind,J,hJ,dense⟩ := fails
    let N (X : Finset (Fin m)) := s.filter (fun u => ∃ g ∈ X, G.Adj u g)
    have hn (X u) : u ∈ N X ↔ u ∈ s ∧ ∃ g ∈ X, G.Adj u g := mem_filter
    have eq : J = N I := by ext u; rw [hJ,hn]
    rw [eq] at dense
    obtain ⟨C,csub,cn,f,inj,hf⟩ := triples s I N hn ine dense
    have cs := csub.trans sub
    apply bad
    by_cases nd : (N C).Nonempty
    · exact restore hw s C (N C) cs (fun u hu v hv => ind u (csub hu) v (csub hv))
        (hn C) nd f inj hf smaller
    · obtain ⟨x,hx⟩ := cn
      exact isolated hw s x (cs hx)
        (fun u hu e => nd ⟨u,(hn C u).mpr ⟨hu,x,hx,e⟩⟩)
        (smaller _ (erase_ssubset (cs hx)))

/-- The small question alone suffices on all graphs of vertex cover at most two. -/
theorem cover_two (small : H1) (hw : ∀ i g, 0 ≤ w i g) (K : Finset (Fin m))
    (hk : K.card ≤ 2) (cover : ∀ u v, G.Adj u v → u ∈ K ∨ v ∈ K) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 w A := by
  have core (s : Finset (Fin m)) (_ : s ⊆ univ) (ne : s.Nonempty)
      (expansion : ∀ I ⊆ s, I.Nonempty → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
        ∀ J : Finset (Fin m), (∀ u, u ∈ J ↔ u ∈ s ∧ ∃ g ∈ I, G.Adj u g) →
          I.card < 3 * J.card) := by
    have lt := cover_bound ne expansion K (fun u _ v _ => cover u v)
    exact small _ G w hw s (by omega)
  obtain ⟨A,ha,ef,_,done⟩ := from_cores hw univ core
  exact ⟨A,ha,fun u => done u (mem_univ _),ef⟩

theorem main : H1 → H2 → type_of% @OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs.main := by
  intro small large m _ G w hw
  suffices good : ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsEF1 w A ∧
      (∀ i, A i ⊆ univ) ∧ ∀ u ∈ univ, (∀ i, u ∉ A i) → ∀ i, ∃ g ∈ A i, G.Adj u g by
    obtain ⟨A,ha,ef,_,done⟩ := good
    exact ⟨A,ha,fun u => done u (mem_univ _),ef⟩
  apply from_cores hw
  intro s _ ne expansion
  by_cases hs : s.card ≤ 7
  · exact small m G w hw s hs
  · exact large m G w hw s (by omega) expansion (cover_bound ne expansion)

end OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R3
