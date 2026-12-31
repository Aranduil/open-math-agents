import OMAStatements.S_mo_247749

-- Source: https://mathoverflow.net/questions/247749 and Per Alexandersson's https://mathoverflow.net/a/247805
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f013206b24faae34e2c87bb3b8add64b230e450d/proofs/mo-247749.lean

open scoped BigOperators
open Sym2

namespace OMA.S_mo_247749

private theorem mem_level_iff {X : Type*} [DecidableEq X] (seed : Finset X)
    (next : X → Finset X) (n : ℕ) (x : X) :
    x ∈ level seed next n ↔ Reach (fun x => x ∈ seed) (fun x y => y ∈ next x) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [level, Reach, Finset.mem_biUnion, ih]

private theorem count_classes (G : Type*) (X : Type*) [Group G] [Fintype G]
    [MulAction G X] [DecidableEq X] (seed : Finset X) (next : X → Finset X)
    (hseed : ∀ (g : G) x, x ∈ seed → g • x ∈ seed)
    (hnext : ∀ (g : G) x y, y ∈ next x → g • y ∈ next (g • x)) (n : ℕ) :
    Nat.card (Classes G (fun x => x ∈ seed) (fun x y => y ∈ next x) n) =
      orbitCount G seed next n := by
  classical
  have stable (g : G) {x : X} (hx : x ∈ level seed next n) : g • x ∈ level seed next n := by
    induction n generalizing x with
    | zero => exact hseed g x hx
    | succ n ih =>
      rw [level, Finset.mem_biUnion] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      exact ⟨g • y, ih hy, hnext g y x hxy⟩
  let S := level seed next n
  let T : SubMulAction G X :=
    ⟨(↑S : Set X), fun g _ hx => stable g hx⟩
  let _ : Fintype T := Fintype.ofFinset S fun _ => Iff.rfl
  let _ : Fintype (MulAction.orbitRel.Quotient G T) := Fintype.ofFinite _
  let _ (g : G) : Fintype (MulAction.fixedBy T g) := Fintype.ofFinite _
  let F := Classes G (fun x => x ∈ seed) (fun x y => y ∈ next x) n
  let toClass : MulAction.orbitRel.Quotient G T → F :=
    Quotient.lift
      (fun x : T => ⟨Quotient.mk _ (x : X), x, (mem_level_iff seed next n x).mp x.property, rfl⟩)
      (by
        rintro a b ⟨g, h⟩
        apply Subtype.ext
        exact Quotient.sound ⟨g, congrArg Subtype.val h⟩)
  have hbij : Function.Bijective toClass := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro x y h
      obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val h)
      exact Quotient.sound ⟨g, Subtype.ext hg⟩
    · rintro ⟨q, x, hx, rfl⟩
      exact ⟨Quotient.mk _ ⟨x, (mem_level_iff seed next n x).mpr hx⟩, rfl⟩
  have hclasses : Nat.card F = Fintype.card (MulAction.orbitRel.Quotient G T) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofBijective toClass hbij).symm
  have hfixed (g : G) :
      Fintype.card (MulAction.fixedBy T g) = (S.filter fun x => g • x = x).card := by
    let e : MulAction.fixedBy T g ≃ (S.filter fun x => g • x = x) :=
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr
          ⟨x.1.property, congrArg Subtype.val x.property⟩⟩
        invFun := fun x =>
          ⟨⟨x, (Finset.mem_filter.mp x.property).1⟩,
            Subtype.ext (Finset.mem_filter.mp x.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
  have hsum := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G T
  simp only [hfixed] at hsum
  change Nat.card F = (∑ g : G, (S.filter fun x => g • x = x).card) / Fintype.card G
  rw [hclasses, hsum, Nat.mul_div_cancel _ Fintype.card_pos]

private theorem mem_vertices {V : Type*} [DecidableEq V] {M : Graph V} {v : V} :
    v ∈ vertices M ↔ Incident M v := by
  simp [vertices, Incident]

private theorem mem_graphSeed {V : Type*} [Fintype V] [DecidableEq V] {M : Graph V} :
    M ∈ graphSeed V ↔ Loop M := by
  simp only [graphSeed, Finset.mem_image, Finset.mem_univ, true_and, Loop, eq_comm]

private theorem mem_graphNext {V : Type*} [Fintype V] [DecidableEq V] {M H : Graph V} :
    H ∈ graphNext M ↔ GraphStep M H := by
  simp only [graphNext, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Multiset.mem_toFinset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    mem_vertices, GraphStep]
  constructor
  · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨e, he, v, hv, w, hw, rfl⟩)
    · exact Or.inl ⟨u, v, hu, hv, rfl⟩
    · exact Or.inr ⟨e, he, v, w, hv, hw.symm, rfl⟩
  · rintro (⟨u, v, hu, hv, rfl⟩ | ⟨e, he, v, w, hv, hw, rfl⟩)
    · exact Or.inl ⟨u, hu, v, hv, rfl⟩
    · exact Or.inr ⟨e, he, v, hv, w, hw.symm, rfl⟩

private theorem incident_relabel {V W : Type*} {f : V → W} {M : Graph V} {w : W} :
    Incident (relabel f M) w ↔ ∃ v, Incident M v ∧ f v = w := by
  simp only [Incident, relabel, Multiset.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hw⟩
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hw
    exact ⟨v, ⟨e, he, hv⟩, rfl⟩
  · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩
    exact ⟨Sym2.map f e, ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨v, hv, rfl⟩⟩

private theorem relabel_split {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V → W)
    {M : Graph V} {e : Sym2 V} (he : e ∈ M) (v w : V) :
    relabel f (split M e v w) = split (relabel f M) (Sym2.map f e) (f v) (f w) := by
  unfold relabel split
  rw [Multiset.map_cons, Multiset.map_add, Multiset.map_erase_of_mem _ _ he]
  induction e using Sym2.ind with | _ a b => rfl

private theorem incident_cons {V : Type*} (M : Graph V) (e : Sym2 V) (x : V) :
    Incident (e ::ₘ M) x ↔ x ∈ e ∨ Incident M x := by
  simp only [Incident, Multiset.mem_cons]
  aesop

private theorem incident_add {V : Type*} (M N : Graph V) (x : V) :
    Incident (M + N) x ↔ Incident M x ∨ Incident N x := by
  simp only [Incident, Multiset.mem_add]
  aesop

private theorem incident_split {V : Type*} [DecidableEq V] {M : Graph V}
    {e : Sym2 V} (he : e ∈ M) {v w x : V} (hw : Incident M w ∨ w = v) :
    Incident (split M e v w) x ↔ Incident M x ∨ x = v := by
  have old : x ∈ e ∨ Incident (M.erase e) x ↔ Incident M x := by
    rw [← incident_cons, Multiset.cons_erase he]
  have pieces : Incident (e.toMultiset.map (fun u => s(u, v))) x ↔ x ∈ e ∨ x = v := by
    induction e using Sym2.ind with | _ a b =>
      simp [Incident, Sym2.mem_iff, or_assoc, or_left_comm]
  rw [split, incident_cons, incident_add, pieces, Sym2.mem_iff]
  aesop

private theorem incident_insert_edge {V : Type*} {M : Graph V} {u v x : V}
    (hu : Incident M u) (hv : Incident M v) :
    Incident (s(u, v) ::ₘ M) x ↔ Incident M x := by
  rw [incident_cons, Sym2.mem_iff]
  aesop

private theorem relabel_step {V W : Type*} [DecidableEq V] [DecidableEq W]
    {M H : Graph V} {f : V → W} (h : GraphStep M H)
    (hinj : Set.InjOn f {v | Incident H v}) :
    GraphStep (relabel f M) (relabel f H) := by
  rcases h with ⟨u, v, hu, hv, rfl⟩ | ⟨e, he, v, w, hv, hw, rfl⟩
  · exact Or.inl ⟨f u, f v, incident_relabel.mpr ⟨u, hu, rfl⟩,
      incident_relabel.mpr ⟨v, hv, rfl⟩, by simp [relabel]⟩
  · refine Or.inr ⟨Sym2.map f e, Multiset.mem_map_of_mem _ he, f v, f w, ?_, ?_,
      relabel_split f he v w⟩
    · intro hfresh
      obtain ⟨a, ha, hfa⟩ := incident_relabel.mp hfresh
      have hav := hinj ((incident_split he hw).mpr (Or.inl ha))
        ((incident_split he hw).mpr (Or.inr rfl)) hfa
      exact hv (hav ▸ ha)
    · exact hw.imp (fun h => incident_relabel.mpr ⟨w, h, rfl⟩) (congrArg f)

private theorem relabel_loop {V W : Type*} {M : Graph V} (f : V → W) (h : Loop M) :
    Loop (relabel f M) := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨f v, rfl⟩

-- One induction tracks both the size of the used palette and the
-- preservation of every step under an injection on the final vertices.
private theorem reach_properties {V W : Type*} [DecidableEq V] [DecidableEq W]
    {n : ℕ} {M : Graph V} (h : Reach Loop GraphStep n M) :
    (vertices M).card ≤ n + 1 ∧
      ∀ f : V → W, Set.InjOn f {v | Incident M v} → Reach Loop GraphStep n (relabel f M) := by
  induction n generalizing M with
  | zero =>
    refine ⟨?_, fun f _ => relabel_loop f h⟩
    obtain ⟨v, rfl⟩ := h
    simp [vertices, Sym2.toFinset_mk_eq]
  | succ n ih =>
    obtain ⟨B, hB, step⟩ := h
    obtain ⟨hb, rel⟩ := ih hB
    have grow : vertices B ⊆ vertices M ∧ (vertices M).card ≤ (vertices B).card + 1 := by
      rcases step with ⟨u, v, hu, hv, rfl⟩ | ⟨e, he, v, w, _, hw, rfl⟩
      · have eq : vertices (s(u, v) ::ₘ B) = vertices B :=
          Finset.ext fun x => by simp only [mem_vertices, incident_insert_edge hu hv]
        rw [eq]
        exact ⟨fun _ hx => hx, Nat.le_succ _⟩
      · have eq : vertices (split B e v w) = insert v (vertices B) := by
          ext x
          simp only [Finset.mem_insert, mem_vertices, incident_split he hw, or_comm]
        rw [eq]
        exact ⟨Finset.subset_insert _ _, Finset.card_insert_le _ _⟩
    refine ⟨grow.2.trans (Nat.add_le_add_right hb 1), fun f hf =>
      ⟨relabel f B, rel f ?_, relabel_step step hf⟩⟩
    exact hf.mono fun _ hx => mem_vertices.mp (grow.1 (mem_vertices.mpr hx))

private theorem palette_suffices (V : Type*) [DecidableEq V] (n : ℕ) (M : Graph V)
    (h : Reach Loop GraphStep n M) :
    ∃ f : V → Fin (n + 1), Set.InjOn f {v | Incident M v} ∧
      Reach Loop GraphStep n (relabel f M) := by
  obtain ⟨hcard, rel⟩ := reach_properties (W := Fin (n + 1)) h
  let e := (vertices M).equivFin
  let i := Fin.castLEEmb hcard
  let f (v : V) : Fin (n + 1) := if hv : v ∈ vertices M then i (e ⟨v, hv⟩) else 0
  have hinj : Set.InjOn f {v | Incident M v} := by
    intro a ha b hb hab
    have ha' : a ∈ vertices M := mem_vertices.mpr ha
    have hb' : b ∈ vertices M := mem_vertices.mpr hb
    simp only [f, dif_pos ha', dif_pos hb'] at hab
    exact congrArg Subtype.val (e.injective (i.injective hab))
  exact ⟨f, hinj, rel f hinj⟩

private theorem graph_count (n : ℕ) :
    Nat.card (Classes (Equiv.Perm (Fin (n + 1)))
      (X := Graph (Fin (n + 1))) Loop GraphStep n) =
      orbitCount (Equiv.Perm (Fin (n + 1))) (graphSeed (Fin (n + 1))) graphNext n := by
  let V := Fin (n + 1)
  simpa only [mem_graphSeed, mem_graphNext] using
    count_classes (Equiv.Perm V) (Graph V) (graphSeed V) graphNext
      (fun g M h => mem_graphSeed.mpr (relabel_loop g (mem_graphSeed.mp h)))
      (fun g M H h => mem_graphNext.mpr (relabel_step (mem_graphNext.mp h) g.injective.injOn)) n

private theorem extend_isomorphism (V : Type*) [Fintype V] [DecidableEq V] (M H : Graph V) :
    (∃ f : V → V, Set.InjOn f {v | Incident M v} ∧ relabel f M = H) ↔
      ∃ g : Equiv.Perm V, g • M = H := by
  classical
  constructor
  · rintro ⟨f, hinj, rfl⟩
    let F : {v // Incident M v} → {v // Incident (relabel f M) v} :=
      fun x => ⟨f x, incident_relabel.mpr ⟨x, x.property, rfl⟩⟩
    have hbij : Function.Bijective F := by
      constructor
      · intro x y hxy
        exact Subtype.ext (hinj x.property y.property (congrArg Subtype.val hxy))
      · rintro ⟨y, hy⟩
        obtain ⟨x, hx, hxy⟩ := incident_relabel.mp hy
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    let e := Equiv.ofBijective F hbij
    refine ⟨e.extendSubtype, ?_⟩
    change relabel e.extendSubtype M = relabel f M
    unfold relabel
    apply Multiset.map_congr rfl
    intro z hz
    apply Sym2.map_congr
    intro x hx
    exact e.extendSubtype_apply_of_mem x ⟨z, hz, hx⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, g.injective.injOn, hg⟩

end OMA.S_mo_247749

open OMA.S_mo_247749 in
theorem OMA.solution : type_of% @OMA.S_mo_247749.main := by
  exact ⟨count_classes, graph_count, palette_suffices, extend_isomorphism⟩
