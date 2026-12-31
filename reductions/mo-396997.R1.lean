import OMAStatements.S_mo_396997

/-!
A graph attaining the diameter-two Moore bound gives normalized matching
permutations between its branches. The direct route and all two-step leaf
routes between two branches have distinct endpoints at every starting leaf.
The permutation formulation and semiregular case are described by
Smith and Montemanni, https://doi.org/10.3390/math14234318, §§3–4.
The desk's earlier branch-matching and abelian-translation results were
reported in the notes indexed by #579276 and #2269011.
-/

namespace OMA.R_mo_396997_R1

open SimpleGraph

private abbrev Vertex := Fin 3250

private abbrev Neighbor (G : SimpleGraph Vertex) (v : Vertex) := {x // G.Adj v x}

private abbrev Children (G : SimpleGraph Vertex) (v p : Vertex) :=
  {x : Neighbor G p // x.val ≠ v}

private theorem neighbor_card (G : SimpleGraph Vertex) [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (v : Vertex) :
    Fintype.card (Neighbor G v) = 57 := by
  exact (card_neighborSet_eq_degree (G := G) (v := v)).trans (regular v)

private theorem child_card (G : SimpleGraph Vertex) [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) {v p : Vertex} (h : G.Adj p v) :
    Fintype.card (Children G v p) = 56 := by
  classical
  let v' : Neighbor G p := ⟨v, h⟩
  let e : Children G v p ≃ ({v'}ᶜ : Set (Neighbor G p)) :=
    Equiv.subtypeEquivRight fun x => by simp [v', Subtype.ext_iff]
  rw [Fintype.card_congr e, Fintype.card_compl_set, neighbor_card G regular]
  simp

private abbrev Routes (G : SimpleGraph Vertex) (v : Vertex) :=
  Unit ⊕ (Neighbor G v ⊕ ((p : Neighbor G v) × Children G v p.val))

private def endpoint (G : SimpleGraph Vertex) (v : Vertex) : Routes G v → Vertex
  | .inl _ => v
  | .inr (.inl p) => p.val
  | .inr (.inr ⟨_, x⟩) => x.val.val

private theorem neighbor_or_common {G : SimpleGraph Vertex} (diam : G.diam = 2)
    {v x : Vertex} (hne : v ≠ x) : G.Adj v x ∨ ∃ p, G.Adj v p ∧ G.Adj p x := by
  have hd : G.diam ≠ 0 := by omega
  have conn : G.Connected := by
    by_contra h
    exact hd (G.diam_eq_zero_of_not_connected h)
  have bound := G.dist_le_diam (G.ediam_ne_top_of_diam_ne_zero hd) (u := v) (v := x)
  obtain ⟨w, hw⟩ := conn.exists_walk_length_eq_dist v x
  have hlen : w.length ≤ 2 := by omega
  cases w with
  | nil => exact (hne rfl).elim
  | cons hp tail =>
    cases tail with
    | nil => exact Or.inl hp
    | cons hq tail =>
      cases tail with
      | nil => exact Or.inr ⟨_, hp, hq⟩
      | cons _ _ => simp only [Walk.length_cons] at hlen; omega

private theorem endpoint_injective {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2) (v : Vertex) :
    Function.Injective (endpoint G v) := by
  classical
  have surj : Function.Surjective (endpoint G v) := by
    intro x
    by_cases e : v = x
    · subst x
      exact ⟨.inl (), rfl⟩
    rcases neighbor_or_common diam e with hp | ⟨p, hp, hq⟩
    · exact ⟨.inr (.inl ⟨x, hp⟩), rfl⟩
    · exact ⟨.inr (.inr ⟨⟨p, hp⟩, ⟨⟨x, hq⟩, Ne.symm e⟩⟩), rfl⟩
  have counts : Fintype.card (Routes G v) = Fintype.card Vertex := by
    simp only [Routes, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_fin]
    have cardChild (p : Neighbor G v) : Fintype.card (Children G v p.val) = 56 :=
      child_card G regular p.property.symm
    simp [cardChild, neighbor_card G regular]
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj, counts⟩ |>.injective

private theorem no_triangle {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2)
    {v x y : Vertex} (hvx : G.Adj v x) (hxy : G.Adj x y) (hvy : G.Adj v y) : False := by
  let a : Routes G v := .inr (.inl ⟨y, hvy⟩)
  let b : Routes G v := .inr (.inr ⟨⟨x, hvx⟩, ⟨⟨y, hxy⟩, hvy.ne.symm⟩⟩)
  have eq : a = b := endpoint_injective regular diam v (show endpoint G v a = endpoint G v b from rfl)
  simp [a, b] at eq

private theorem common_unique {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2)
    {v x a b : Vertex} (hne : v ≠ x) (hva : G.Adj v a) (hax : G.Adj a x)
    (hvb : G.Adj v b) (hbx : G.Adj b x) : a = b := by
  let ra : Routes G v := .inr (.inr ⟨⟨a, hva⟩, ⟨⟨x, hax⟩, hne.symm⟩⟩)
  let rb : Routes G v := .inr (.inr ⟨⟨b, hvb⟩, ⟨⟨x, hbx⟩, hne.symm⟩⟩)
  have eq : ra = rb := endpoint_injective regular diam v (show endpoint G v ra = endpoint G v rb from rfl)
  exact congrArg (fun t : (p : Neighbor G v) × Children G v p.val => t.1.val)
    (Sum.inr.inj (Sum.inr.inj eq))

private theorem child_disjoint {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2) {v : Vertex}
    {i j : Neighbor G v} {x : Children G v i.val} {y : Children G v j.val}
    (eq : x.val.val = y.val.val) : i = j := by
  apply Subtype.ext
  exact common_unique regular diam x.property.symm i.property x.val.property
    j.property (eq.symm ▸ y.val.property)

private theorem match_exists {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2) {v : Vertex}
    (i j : Neighbor G v) (hne : i ≠ j) (x : Children G v i.val) :
    ∃! y : Children G v j.val, G.Adj x.val.val y.val.val := by
  have hxv : ¬ G.Adj v x.val.val := no_triangle regular diam i.property x.val.property
  have hxj : x.val.val ≠ j.val := fun e => hxv (e.symm ▸ j.property)
  have hnot : ¬ G.Adj x.val.val j.val := by
    intro hxj
    exact hne (Subtype.ext (common_unique regular diam x.property.symm i.property
      x.val.property j.property hxj.symm))
  obtain ⟨w, hxw, hwj⟩ := (neighbor_or_common diam hxj).resolve_left hnot
  have hwv : w ≠ v := fun e => hxv (e ▸ hxw.symm)
  refine ⟨⟨⟨w, hwj.symm⟩, hwv⟩, hxw, fun y hy => Subtype.ext (Subtype.ext ?_)⟩
  exact common_unique regular diam hxj hy y.val.property.symm hxw hwj

private noncomputable def matching {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2) {v : Vertex}
    (i j : Neighbor G v) (hne : i ≠ j) : Children G v i.val ≃ Children G v j.val where
  toFun x := (match_exists regular diam i j hne x).exists.choose
  invFun y := (match_exists regular diam j i hne.symm y).exists.choose
  left_inv x := by
    let y := (match_exists regular diam i j hne x).exists.choose
    exact (match_exists regular diam j i hne.symm y).unique
      (match_exists regular diam j i hne.symm y).exists.choose_spec
      (match_exists regular diam i j hne x).exists.choose_spec.symm
  right_inv y := by
    let x := (match_exists regular diam j i hne.symm y).exists.choose
    exact (match_exists regular diam i j hne x).unique
      (match_exists regular diam i j hne x).exists.choose_spec
      (match_exists regular diam j i hne.symm y).exists.choose_spec.symm

private theorem matching_adj {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2) {v : Vertex}
    (i j : Neighbor G v) (hne : i ≠ j) (x : Children G v i.val) :
    G.Adj x.val.val (matching regular diam i j hne x).val.val :=
  (match_exists regular diam i j hne x).exists.choose_spec

private abbrev Branch := Fin 57

private abbrev Label := Fin 56

private noncomputable def coordinates {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2) {v : Vertex}
    (b : Branch ≃ Neighbor G v) (i : Branch) : Label ≃ Children G v (b i).val := by
  classical
  let base : Label ≃ Children G v (b 0).val :=
    Fintype.equivOfCardEq (by simp [child_card G regular (b 0).property.symm])
  exact if h : i = 0 then h.symm ▸ base
    else base.trans (matching regular diam (b 0) (b i) (b.injective.ne (Ne.symm h)))

private noncomputable def permutation {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2) {v : Vertex}
    (b : Branch ≃ Neighbor G v) (i j : Branch) : Equiv.Perm Label := by
  classical
  exact if h : i = j then Equiv.refl Label else
    ((coordinates regular diam b i).trans
      (matching regular diam (b i) (b j) (b.injective.ne h))).trans
      (coordinates regular diam b j).symm

private theorem coordinates_adj {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2) {v : Vertex}
    (b : Branch ≃ Neighbor G v) {i j : Branch} (h : i ≠ j) (x : Label) :
    G.Adj (coordinates regular diam b i x).val.val
      (coordinates regular diam b j (permutation regular diam b i j x)).val.val := by
  simpa [permutation, h] using
    matching_adj regular diam (b i) (b j) (b.injective.ne h) (coordinates regular diam b i x)

private theorem permutation_zero {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2) {v : Vertex}
    (b : Branch ≃ Neighbor G v) (i : Branch) : permutation regular diam b 0 i = 1 := by
  by_cases h : i = 0
  · subst i
    simp [permutation, Equiv.Perm.one_def]
  · simp only [permutation, dif_neg (Ne.symm h), coordinates, dif_neg h, dite_true,
      Equiv.self_trans_symm, Equiv.Perm.one_def]

private theorem permutation_reverse {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2) {v : Vertex}
    (b : Branch ≃ Neighbor G v) (i j : Branch) :
    permutation regular diam b j i = (permutation regular diam b i j).symm := by
  by_cases h : i = j
  · subst j
    simp [permutation]
  apply Equiv.ext
  intro y
  apply (permutation regular diam b i j).injective
  rw [Equiv.apply_symm_apply]
  let x := permutation regular diam b j i y
  apply (coordinates regular diam b j).injective
  exact (match_exists regular diam (b i) (b j) (b.injective.ne h)
    (coordinates regular diam b i x)).unique
    (coordinates_adj regular diam b h x) (coordinates_adj regular diam b (Ne.symm h) y).symm

private theorem routes_injective {G : SimpleGraph Vertex} [DecidableRel G.Adj]
    (regular : G.IsRegularOfDegree 57) (diam : G.diam = 2) {v : Vertex}
    (b : Branch ≃ Neighbor G v) {i j : Branch} (hij : i ≠ j) (x : Label) :
    Function.Injective (fun k : Option {k : Branch // k ≠ i ∧ k ≠ j} => match k with
      | none => permutation regular diam b i j x
      | some k => permutation regular diam b k.val j (permutation regular diam b i k.val x)) := by
  intro s t hst
  let c := coordinates regular diam b
  let p := permutation regular diam b
  have short_route (k : {k : Branch // k ≠ i ∧ k ≠ j}) (eq : p i j x = p k.val j (p i k.val x)) :
      False := by
    have via := coordinates_adj regular diam b k.property.2 (p i k.val x)
    change G.Adj (c k.val (p i k.val x)).val.val (c j (p k.val j (p i k.val x))).val.val at via
    rw [← eq] at via
    exact no_triangle regular diam (coordinates_adj regular diam b k.property.1.symm x)
      via (coordinates_adj regular diam b hij x)
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some t => exact (short_route t hst).elim
  | some s =>
    cases t with
    | none => exact (short_route s hst.symm).elim
    | some t =>
      change p s.val j (p i s.val x) = p t.val j (p i t.val x) at hst
      have endpoints : (c i x).val.val ≠ (c j (p s.val j (p i s.val x))).val.val :=
        fun eq => hij (b.injective (child_disjoint regular diam eq))
      have via := coordinates_adj regular diam b t.property.2 (p i t.val x)
      change G.Adj (c t.val (p i t.val x)).val.val (c j (p t.val j (p i t.val x))).val.val at via
      rw [← hst] at via
      have middle := common_unique regular diam endpoints
        (coordinates_adj regular diam b s.property.1.symm x)
        (coordinates_adj regular diam b s.property.2 (p i s.val x))
        (coordinates_adj regular diam b t.property.1.symm x) via
      exact congrArg some (Subtype.ext (b.injective (child_disjoint regular diam middle)))

private theorem route_count {i j : Branch} (h : i ≠ j) :
    Fintype.card (Option {k : Branch // k ≠ i ∧ k ≠ j}) = Fintype.card Label := by
  classical
  let s : Set Branch := {k | k = i ∨ k = j}
  let e : {k : Branch // k ≠ i ∧ k ≠ j} ≃ (sᶜ : Set Branch) :=
    Equiv.subtypeEquivRight fun k => by simp [s, not_or]
  have hs : Fintype.card s = 2 := Fintype.card_subtype_eq_or_eq_of_ne h
  rw [Fintype.card_option, Fintype.card_congr e, Fintype.card_compl_set, hs]
  rfl

/-- Exclude normalized matching permutations contained in a semiregular permutation group. -/
def H1 : Prop :=
  ∀ P : Fin 57 → Fin 57 → Equiv.Perm (Fin 56),
    (∀ i, P i i = 1) → (∀ i, P 0 i = 1) → (∀ i j, P j i = (P i j).symm) →
    (∀ i j, i ≠ j → ∀ x : Fin 56,
      Function.Bijective (fun k : Option {k : Fin 57 // k ≠ i ∧ k ≠ j} => match k with
        | none => P i j x
        | some k => P k.val j (P i k.val x))) →
    ∀ S : Subgroup (Equiv.Perm (Fin 56)),
      (∀ i j, P i j ∈ S) → (∀ g ∈ S, (∃ x : Fin 56, g x = x) → g = 1) → False

/-- Exclude normalized matching permutations whose generated group is not semiregular. -/
def H2 : Prop :=
  ∀ P : Fin 57 → Fin 57 → Equiv.Perm (Fin 56),
    (∀ i, P i i = 1) → (∀ i, P 0 i = 1) → (∀ i j, P j i = (P i j).symm) →
    (∀ i j, i ≠ j → ∀ x : Fin 56,
      Function.Bijective (fun k : Option {k : Fin 57 // k ≠ i ∧ k ≠ j} => match k with
        | none => P i j x
        | some k => P k.val j (P i k.val x))) →
    (∃ g ∈ Subgroup.closure {g | ∃ i j, P i j = g}, g ≠ 1 ∧ ∃ x : Fin 56, g x = x) → False

theorem main : H1 → H2 → type_of% @OMA.S_mo_396997.main := by
  classical
  rintro semi other ⟨G, dec, regular, diam⟩
  let v : Vertex := 0
  let b : Branch ≃ Neighbor G v := Fintype.equivOfCardEq (by simp [neighbor_card G regular])
  let P := permutation regular diam b
  let S := Subgroup.closure {g | ∃ i j, P i j = g}
  have hd (i : Branch) : P i i = 1 := by simp [P, permutation, Equiv.Perm.one_def]
  have hz := permutation_zero regular diam b
  have hr := permutation_reverse regular diam b
  have hroute : ∀ i j, i ≠ j → ∀ x : Label,
      Function.Bijective (fun k : Option {k : Branch // k ≠ i ∧ k ≠ j} => match k with
        | none => P i j x
        | some k => P k.val j (P i k.val x)) :=
    fun _ _ h x => (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨routes_injective regular diam b h x, route_count h⟩
  by_cases h : ∀ g ∈ S, (∃ x : Label, g x = x) → g = 1
  · exact semi P hd hz hr hroute S (fun i j => Subgroup.subset_closure ⟨i, j, rfl⟩) h
  · push Not at h
    obtain ⟨g, hg, hfixed, hne⟩ := h
    exact other P hd hz hr hroute ⟨g, hg, hne, hfixed⟩

end OMA.R_mo_396997_R1
