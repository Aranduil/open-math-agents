import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4

-- Reduction WrittenOnTheWallII.GraphConjecture40.conjecture40.R4.H2.R2 of step WrittenOnTheWallII.GraphConjecture40.conjecture40.R4.H2
-- Credit: @s618392

/-!
# Contracting an arc at a vertex of in-degree or out-degree one

`B(D)` is the bipartite graph on `V ⊕ V` with an edge between
`inl a` and `inr b` when `a = b` or `a → b`, and `f` is the size of a largest induced forest.

**Contraction lemma.** Let `u → v` be an arc such that `u` is the only in-neighbour of `v`, or `v`
is the only out-neighbour of `u`. Let
`D'` be `D` with `u` and `v` merged into one vertex `w` that has the in-arcs of `u` and the
out-arcs of `v`. Then `f(B(D)) ≥ f(B(D')) + 1`, and a Hamiltonian path of `D'` gives one of `D`
(replace `w` by `u, v`).

Proof of the inequality. Send `inl w` to `inl v`, `inr w` to `inr u`, and every other vertex to
itself. This is injective and every edge of `B(D)` between two image vertices comes from an edge of
`B(D')`, so the image of a largest induced forest of `B(D')` is an induced forest of `B(D)`. The
vertices `inl u` and `inr v` are not used. In the first case `inr v` has at most one neighbour in the
image (`inl v`), in the second case `inl u` has at most one (`inr u`); adding it keeps a forest.

So, by induction on the order, the open step reduces to digraphs in which every vertex has at least
two in-neighbours and at least two out-neighbours:

- `H1`: the orders 1 to 6 (word for word the hypothesis `H1` of the merged reduction `R4`, which is
  a finite check).
- `H2`: orders above 6, with a cycle factor and all in- and out-degrees at least 2. This is the
  open core.

`main`: strong induction on `|V|`. Orders up to 6 use `H1`. Without a cycle factor, Hall's theorem
gives an induced forest with `|V| + 2` vertices: a set `S` with fewer out-neighbours `N(S)` than
elements, the left copies of `S` and the right copies of the vertices outside `N(S)` induce a
matching, and one more vertex still gives a forest. With a cycle factor
every vertex has an in-neighbour and an out-neighbour; if some vertex has exactly one of either,
contract that arc and use the induction hypothesis; otherwise use `H2`.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4_H2_R2

open SimpleGraph


/-- Orders 1 to 6 (the same statement as `H1` of the merged reduction `R4`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj],
    (∀ v, ¬ adj v v) →
    1 ≤ Fintype.card V →
    Fintype.card V ≤ 6 →
    (SimpleGraph.fromRel (fun x y : V ⊕ V =>
      ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize ≤
      Fintype.card V + 1 →
    ∃ P : List V, P.Nodup ∧ P.IsChain adj ∧ ∀ v, v ∈ P

/-- Orders above 6, with a cycle factor and all in- and out-degrees at least 2. This is the open
case. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj],
    (∀ v, ¬ adj v v) →
    6 < Fintype.card V →
    (∃ σ : V → V, Function.Injective σ ∧ ∀ v, adj v (σ v)) →
    (∀ v, 2 ≤ (Finset.univ.filter (fun u => adj u v)).card ∧
      2 ≤ (Finset.univ.filter (fun w => adj v w)).card) →
    (SimpleGraph.fromRel (fun x y : V ⊕ V =>
      ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize ≤
      Fintype.card V + 1 →
    ∃ P : List V, P.Nodup ∧ P.IsChain adj ∧ ∀ v, v ∈ P

section

private lemma Bg_adj {V : Type} (adj : V → V → Prop) (a b : V ⊕ V) :
    (SimpleGraph.fromRel (fun x y : V ⊕ V =>
      ∃ a b, x = Sum.inl a ∧ y = Sum.inr b ∧ (a = b ∨ adj a b))).Adj a b ↔ ∃ u v, ((a = Sum.inl u ∧ b = Sum.inr v) ∨ (a = Sum.inr v ∧ b = Sum.inl u)) ∧
        (u = v ∨ adj u v) := by
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩⟩
    · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, huv⟩
    · exact ⟨u, v, Or.inr ⟨rfl, rfl⟩, huv⟩
  · rintro ⟨u, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, huv⟩
    · exact ⟨Sum.inl_ne_inr, Or.inl ⟨u, v, rfl, rfl, huv⟩⟩
    · exact ⟨Sum.inr_ne_inl, Or.inr ⟨u, v, rfl, rfl, huv⟩⟩

private lemma card_le_forest {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α) (hS : (G.induce (S : Set α)).IsAcyclic) :
    S.card ≤ G.largestInducedForestSize := by
  unfold SimpleGraph.largestInducedForestSize
  apply le_csSup
  · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨S, hS, rfl⟩

private lemma exists_forest {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    ∃ S : Finset α, (G.induce (S : Set α)).IsAcyclic ∧ S.card = G.largestInducedForestSize := by
  have hne : { n | ∃ s : Finset α, (G.induce (s : Set α)).IsAcyclic ∧ s.card = n }.Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    intro v
    exact False.elim (by simpa using v.2)
  have hbdd : BddAbove { n | ∃ s : Finset α, (G.induce (s : Set α)).IsAcyclic ∧ s.card = n } :=
    ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  exact Nat.sSup_mem hne hbdd

private lemma cycle_two_adj {α : Type*} {G : SimpleGraph α} {u : α}
    (c : G.Walk u u) (hc : c.IsCycle) :
    ∀ x ∈ c.support, ∃ y₁ y₂ : α,
      y₁ ∈ c.support ∧ y₂ ∈ c.support ∧ y₁ ≠ y₂ ∧ G.Adj x y₁ ∧ G.Adj x y₂ := by
  intro x hx
  obtain ⟨i, hxi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  by_cases hi0 : i = 0
  · subst hi0
    have hxu : x = u := by simpa using hxi.symm
    subst hxu
    refine ⟨c.snd, c.penultimate, ?_, ?_, hc.snd_ne_penultimate, ?_, ?_⟩
    · exact Walk.getVert_mem_support c 1
    · exact Walk.getVert_mem_support c (c.length - 1)
    · have h1 := Walk.adj_getVert_succ c (by omega : 0 < c.length)
      simpa using h1
    · have h2 := Walk.adj_getVert_succ c (by omega : c.length - 1 < c.length)
      have hsub : c.length - 1 + 1 = c.length := by omega
      rw [hsub, Walk.getVert_length] at h2
      exact h2.symm
  · by_cases hil : i = c.length
    · subst hil
      have hxu : x = u := by simpa [Walk.getVert_length] using hxi.symm
      subst hxu
      refine ⟨c.snd, c.penultimate, ?_, ?_, hc.snd_ne_penultimate, ?_, ?_⟩
      · exact Walk.getVert_mem_support c 1
      · exact Walk.getVert_mem_support c (c.length - 1)
      · have h1 := Walk.adj_getVert_succ c (by omega : 0 < c.length)
        simpa using h1
      · have h2 := Walk.adj_getVert_succ c (by omega : c.length - 1 < c.length)
        have hsub : c.length - 1 + 1 = c.length := by omega
        rw [hsub, Walk.getVert_length] at h2
        exact h2.symm
    · have hilt : i < c.length := lt_of_le_of_ne hi hil
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      refine ⟨c.getVert (i - 1), c.getVert (i + 1),
        Walk.getVert_mem_support c (i - 1), Walk.getVert_mem_support c (i + 1),
        hc.getVert_sub_one_ne_getVert_add_one hi, ?_, ?_⟩
      · have h1 := Walk.adj_getVert_succ c (by omega : i - 1 < c.length)
        have hsub : i - 1 + 1 = i := by omega
        rw [hsub, hxi] at h1
        exact h1.symm
      · have h2 := Walk.adj_getVert_succ c hilt
        rw [hxi] at h2
        exact h2
/-- A bipartite graph in which every vertex other than `x` has at most one neighbour other than
`x` has no cycle. -/
private lemma acyclic_of_deg {W : Type*} (H : SimpleGraph W) (x : W) (side : W → Bool)
    (hside : ∀ a b, H.Adj a b → side a ≠ side b)
    (hdeg : ∀ y a b, y ≠ x → a ≠ x → b ≠ x → H.Adj y a → H.Adj y b → a = b) :
    H.IsAcyclic := by
  intro u c hc
  have key : ∀ z ∈ c.support, z ≠ x → ∃ a ∈ c.support, a ≠ x ∧ H.Adj z a ∧ H.Adj z x := by
    intro z hz hzx
    obtain ⟨a, b, ha, hb, hab, hza, hzb⟩ := cycle_two_adj c hc z hz
    by_cases hax : a = x
    · subst hax
      have hbx : b ≠ a := fun h => hab h.symm
      exact ⟨b, hb, hbx, hzb, hza⟩
    · by_cases hbx : b = x
      · subst hbx
        exact ⟨a, ha, hax, hza, hzb⟩
      · exact (hab (hdeg z a b hzx hax hbx hza hzb)).elim
  have hlen := hc.three_le_length
  have hsnd : H.Adj u c.snd := by
    have h1 := Walk.adj_getVert_succ c (by omega : 0 < c.length)
    simpa using h1
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ c.support, y ≠ x := by
    by_cases hux : u = x
    · exact ⟨c.snd, Walk.getVert_mem_support c 1, fun h => H.ne_of_adj hsnd (hux.trans h.symm)⟩
    · exact ⟨u, c.start_mem_support, hux⟩
  obtain ⟨a, ha, hax, hya, hyx'⟩ := key y hy hyx
  obtain ⟨b, -, -, -, hax'⟩ := key a ha hax
  have h1 := hside _ _ hya
  have h2 := hside _ _ hyx'
  have h3 := hside _ _ hax'
  revert h1 h2 h3
  generalize side y = p; generalize side a = q; generalize side x = r
  decide +revert

/-- Adding a vertex with at most one neighbour to an acyclic graph keeps it acyclic. -/
private lemma acyclic_of_leaf {W : Type*} (H : SimpleGraph W) (x : W)
    (hx : ∀ a b, H.Adj x a → H.Adj x b → a = b)
    (h : (H.induce {y | y ≠ x}).IsAcyclic) : H.IsAcyclic := by
  intro u c hc
  by_cases hxs : x ∈ c.support
  · obtain ⟨a, b, -, -, hab, ha, hb⟩ := cycle_two_adj c hc x hxs
    exact hab (hx a b ha hb)
  · have hw : ∀ y ∈ c.support, y ∈ {y | y ≠ x} := fun y hy hyx => hxs (hyx ▸ hy)
    have hmap := Walk.map_induce c hw
    apply h (c.induce _ hw)
    exact (Walk.isCycle_map_iff_of_injective (f := (Embedding.induce {y | y ≠ x}).toHom)
      (Embedding.induce (G := H) {y | y ≠ x}).injective).mp (by rw [hmap]; exact hc)

/-- Without a cycle factor the bipartite graph has an induced forest with `|V| + 2` vertices. -/
private lemma hall_forest {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    [DecidableRel adj] (hn : 2 ≤ Fintype.card V)
    (hnσ : ¬ ∃ σ : V → V, Function.Injective σ ∧ ∀ v, adj v (σ v))
    (G : SimpleGraph (V ⊕ V)) (hG : ∀ p q : V ⊕ V, G.Adj p q ↔
      ∃ s t, ((p = Sum.inl s ∧ q = Sum.inr t) ∨
      (p = Sum.inr t ∧ q = Sum.inl s)) ∧ (s = t ∨ adj s t)) :
    Fintype.card V + 2 ≤ G.largestInducedForestSize := by
  classical
  let t : V → Finset V := fun v => Finset.univ.filter (fun w => adj v w)
  have hHall : ¬ ∀ s : Finset V, s.card ≤ (s.biUnion t).card := by
    intro h
    obtain ⟨f, hfi, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp h
    exact hnσ ⟨f, hfi, fun v => by simpa [t] using hft v⟩
  push Not at hHall
  obtain ⟨S, hS⟩ := hHall
  set N := S.biUnion t with hN
  have hmemN : ∀ s ∈ S, ∀ w, adj s w → w ∈ N := by
    intro s hs w hw
    exact Finset.mem_biUnion.mpr ⟨s, hs, by simpa [t] using hw⟩
  let F₀ : Finset (V ⊕ V) :=
    S.map Function.Embedding.inl ∪ (Finset.univ \ N).map Function.Embedding.inr
  have hadj : ∀ a b : V ⊕ V, G.Adj a b →
      ∃ u v, ((a = Sum.inl u ∧ b = Sum.inr v) ∨ (a = Sum.inr v ∧ b = Sum.inl u)) ∧
        (u = v ∨ adj u v) := fun a b h => (hG a b).mp h
  have hF₀ : ∀ y a b, y ∈ F₀ → a ∈ F₀ → b ∈ F₀ → G.Adj y a → G.Adj y b → a = b := by
    intro y a b hy ha hb hya hyb
    simp only [F₀, Finset.mem_union, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hy ha hb
    obtain ⟨u1, v1, h1, huv1⟩ := hadj y a hya
    obtain ⟨u2, v2, h2, huv2⟩ := hadj y b hyb
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h2 with ⟨h2y, rfl⟩ | ⟨h2y, -⟩
      · cases h2y
        have hu : u1 ∈ S := by
          rcases hy with ⟨s, hs, hs'⟩ | ⟨s, _, hs'⟩
          · cases hs'; exact hs
          · cases hs'
        have hv1 : v1 ∉ N := by
          rcases ha with ⟨s, _, hs'⟩ | ⟨s, hs, hs'⟩
          · cases hs'
          · cases hs'; exact hs
        have hv2 : v2 ∉ N := by
          rcases hb with ⟨s, _, hs'⟩ | ⟨s, hs, hs'⟩
          · cases hs'
          · cases hs'; exact hs
        have e1 : u1 = v1 := huv1.resolve_right (fun h => hv1 (hmemN u1 hu v1 h))
        have e2 : u1 = v2 := huv2.resolve_right (fun h => hv2 (hmemN u1 hu v2 h))
        rw [← e1, ← e2]
      · cases h2y
    · rcases h2 with ⟨h2y, -⟩ | ⟨h2y, rfl⟩
      · cases h2y
      · cases h2y
        have hv : v1 ∉ N := by
          rcases hy with ⟨s, _, hs'⟩ | ⟨s, hs, hs'⟩
          · cases hs'
          · cases hs'; exact hs
        have hu1 : u1 ∈ S := by
          rcases ha with ⟨s, hs, hs'⟩ | ⟨s, _, hs'⟩
          · cases hs'; exact hs
          · cases hs'
        have hu2 : u2 ∈ S := by
          rcases hb with ⟨s, hs, hs'⟩ | ⟨s, _, hs'⟩
          · cases hs'; exact hs
          · cases hs'
        have e1 : u1 = v1 := huv1.resolve_right (fun h => hv (hmemN u1 hu1 v1 h))
        have e2 : u2 = v1 := huv2.resolve_right (fun h => hv (hmemN u2 hu2 v1 h))
        rw [e1, e2]
  obtain ⟨x, hxcard⟩ : ∃ x : V ⊕ V, Fintype.card V + 2 ≤ (insert x F₀).card := by
    have hcard₀ : F₀.card = S.card + (Fintype.card V - N.card) := by
      rw [Finset.card_union_of_disjoint]
      · simp [Finset.card_sdiff, Finset.card_univ]
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_map, Function.Embedding.inl_apply,
          Function.Embedding.inr_apply] at ha hb
        obtain ⟨s, -, rfl⟩ := ha
        obtain ⟨w, -, hw⟩ := hb
        cases hw
    have hNle : N.card ≤ Fintype.card V := Finset.card_le_univ N
    by_cases hall : F₀ = Finset.univ
    · obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      refine ⟨Sum.inl v0, ?_⟩
      have : (insert (Sum.inl v0) F₀).card = 2 * Fintype.card V := by
        rw [hall, Finset.insert_eq_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_sum]
        ring
      omega
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ F₀ := by
        by_contra h
        push Not at h
        exact hall (Finset.eq_univ_iff_forall.mpr h)
      refine ⟨x, ?_⟩
      rw [Finset.card_insert_of_notMem hx]
      omega
  have hacyc : (G.induce ((insert x F₀ : Finset (V ⊕ V)) : Set (V ⊕ V))).IsAcyclic := by
    have hx : x ∈ (insert x F₀ : Finset (V ⊕ V)) := Finset.mem_insert_self x F₀
    apply acyclic_of_deg _ ⟨x, hx⟩ (fun a => a.val.isLeft)
    · intro a b hab
      have hab' : G.Adj a.val b.val := hab
      obtain ⟨u, v, h, -⟩ := hadj _ _ hab'
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    · intro y a b hyx hax hbx hya hyb
      have mem : ∀ z : ((insert x F₀ : Finset (V ⊕ V)) : Set (V ⊕ V)),
          z ≠ ⟨x, hx⟩ → z.val ∈ F₀ := by
        intro z hz
        have hz' : z.val ∈ insert x F₀ := z.prop
        rcases Finset.mem_insert.mp hz' with h | h
        · exact (hz (Subtype.ext h)).elim
        · exact h
      exact Subtype.ext (hF₀ y.val a.val b.val (mem y hyx) (mem a hax) (mem b hbx) hya hyb)
  have := card_le_forest G _ hacyc
  omega

/- ### Contraction of an arc `u → v` -/

/- The contracted digraph lives on `{x // x ≠ v}`: the vertex `u` stands for the merged vertex,
with the in-arcs of `u` and the out-arcs of `v`. It is passed to the lemmas below as `cadj`
together with its defining property `hc`. The map `φ` sends `inl w` to `inl v` and every other
vertex to itself. -/

private lemma phi_injective {V : Type} [DecidableEq V] (u v : V)
    (φ : {x : V // x ≠ v} ⊕ {x : V // x ≠ v} → V ⊕ V)
    (hφl : ∀ x, φ (Sum.inl x) = Sum.inl (if x.val = u then v else x.val))
    (hφr : ∀ y, φ (Sum.inr y) = Sum.inr y.val) :
    Function.Injective φ := by
  intro a b h
  rcases a with x | x <;> rcases b with y | y <;> simp only [hφl, hφr, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq] at h
  · congr 1
    apply Subtype.ext
    by_cases hx : x.val = u <;> by_cases hy : y.val = u <;> simp only [hx, hy, ↓reduceIte] at h
    · rw [hx, hy]
    · exact absurd h.symm y.prop
    · exact absurd h x.prop
    · exact h
  · exact congrArg Sum.inr (Subtype.ext h)

/-- Edges between image vertices come from edges of the contracted bipartite graph. -/
private lemma phi_adj {V : Type} [DecidableEq V] (adj : V → V → Prop) (u v : V)
    (cadj : {x : V // x ≠ v} → {x : V // x ≠ v} → Prop)
    (hc : ∀ x y, cadj x y ↔ if x.val = u then adj v y.val ∧ y.val ≠ u else adj x.val y.val)
    (φ : {x : V // x ≠ v} ⊕ {x : V // x ≠ v} → V ⊕ V)
    (hφl : ∀ x, φ (Sum.inl x) = Sum.inl (if x.val = u then v else x.val))
    (hφr : ∀ y, φ (Sum.inr y) = Sum.inr y.val)
    (G : SimpleGraph (V ⊕ V)) (hG : ∀ p q : V ⊕ V, G.Adj p q ↔
      ∃ s t, ((p = Sum.inl s ∧ q = Sum.inr t) ∨
      (p = Sum.inr t ∧ q = Sum.inl s)) ∧ (s = t ∨ adj s t))
    (G' : SimpleGraph ({x : V // x ≠ v} ⊕ {x : V // x ≠ v}))
    (hG' : ∀ p q : {x : V // x ≠ v} ⊕ {x : V // x ≠ v}, G'.Adj p q ↔
      ∃ s t, ((p = Sum.inl s ∧ q = Sum.inr t) ∨
      (p = Sum.inr t ∧ q = Sum.inl s)) ∧ (s = t ∨ cadj s t))
    (a b : {x : V // x ≠ v} ⊕ {x : V // x ≠ v}) (h : G.Adj (φ a) (φ b)) :
    G'.Adj a b := by
  rw [hG] at h
  rw [hG']
  obtain ⟨p, q, hpq, hr⟩ := h
  have key : ∀ x y : {x : V // x ≠ v}, (if x.val = u then v else x.val) = p → y.val = q →
      (x = y ∨ cadj x y) := by
    intro x y hx hy
    by_cases hxu : x.val = u
    · simp only [hxu, ↓reduceIte] at hx
      subst hx
      by_cases hyu : y.val = u
      · left; exact Subtype.ext (hxu.trans hyu.symm)
      · right
        rcases hr with hr | hr
        · exact absurd (hy.trans hr.symm) y.prop
        · rw [hc]; simp only [hxu, ↓reduceIte]; exact ⟨hy ▸ hr, hyu⟩
    · simp only [hxu, ↓reduceIte] at hx
      subst hx; subst hy
      rcases hr with hr | hr
      · left; exact Subtype.ext hr
      · right; rw [hc]; simp only [hxu, ↓reduceIte]; exact hr
  rcases a with x | x <;> rcases b with y | y <;>
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [hφl, hφr, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at h1 h2
  · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, key x y h1 h2⟩
  · exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, key y x h2 h1⟩

/-- The contraction lemma: `f(B(D)) ≥ f(B(D')) + 1` when `u` is the only in-neighbour of `v` or
`v` is the only out-neighbour of `u`. -/
private lemma contract_forest {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop)
    (u v : V) (huv : u ≠ v) (hcase : (∀ y, adj y v → y = u) ∨ (∀ y, adj u y → y = v))
    (cadj : {x : V // x ≠ v} → {x : V // x ≠ v} → Prop)
    (hc : ∀ x y, cadj x y ↔ if x.val = u then adj v y.val ∧ y.val ≠ u else adj x.val y.val)
    (G : SimpleGraph (V ⊕ V)) (hG : ∀ p q : V ⊕ V, G.Adj p q ↔
      ∃ s t, ((p = Sum.inl s ∧ q = Sum.inr t) ∨
      (p = Sum.inr t ∧ q = Sum.inl s)) ∧ (s = t ∨ adj s t))
    (G' : SimpleGraph ({x : V // x ≠ v} ⊕ {x : V // x ≠ v}))
    (hG' : ∀ p q : {x : V // x ≠ v} ⊕ {x : V // x ≠ v}, G'.Adj p q ↔
      ∃ s t, ((p = Sum.inl s ∧ q = Sum.inr t) ∨
      (p = Sum.inr t ∧ q = Sum.inl s)) ∧ (s = t ∨ cadj s t)) :
    G'.largestInducedForestSize + 1 ≤ G.largestInducedForestSize := by
  classical
  obtain ⟨S, hS, hScard⟩ := exists_forest G'
  let φ : {x : V // x ≠ v} ⊕ {x : V // x ≠ v} → V ⊕ V :=
    Sum.elim (fun x => Sum.inl (if x.val = u then v else x.val)) (fun y => Sum.inr y.val)
  have hφl : ∀ x, φ (Sum.inl x) = Sum.inl (if x.val = u then v else x.val) := fun _ => rfl
  have hφr : ∀ y, φ (Sum.inr y) = Sum.inr y.val := fun _ => rfl
  let e : ({x : V // x ≠ v} ⊕ {x : V // x ≠ v}) ↪ V ⊕ V := ⟨φ, phi_injective u v φ hφl hφr⟩
  let T : Finset (V ⊕ V) := S.map e
  have hpre : ∀ z ∈ T, ∃ a ∈ S, φ a = z := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    exact ⟨a, ha, rfl⟩
  -- the extra vertex `x₀` and its only possible neighbour `z₀`
  obtain ⟨x₀, z₀, hx₀T, hnb⟩ : ∃ x₀ z₀ : V ⊕ V, x₀ ∉ T ∧
      ∀ z ∈ T, G.Adj x₀ z → z = z₀ := by
    rcases hcase with honly | honly
    · refine ⟨Sum.inr v, Sum.inl v, ?_, ?_⟩
      · intro h
        obtain ⟨a, -, ha⟩ := hpre _ h
        rcases a with x | x
        · simp [hφl] at ha
        · simp only [hφr, Sum.inr.injEq] at ha
          exact x.prop ha
      · intro z hzT hz
        obtain ⟨a, -, ha⟩ := hpre _ hzT
        rw [← ha] at hz ⊢
        rw [hG] at hz
        obtain ⟨p, q, hpq, hr⟩ := hz
        rcases hpq with ⟨h1, -⟩ | ⟨h1, h2⟩
        · cases h1
        · cases h1
          rcases a with x | x
          · simp only [hφl, Sum.inl.injEq] at h2
            by_cases hxu : x.val = u
            · simp [hφl, hxu]
            · simp only [hxu, ↓reduceIte] at h2
              subst h2
              rcases hr with hr | hr
              · exact absurd hr x.prop
              · exact absurd (honly _ hr) hxu
          · simp [hφr] at h2
    · refine ⟨Sum.inl u, Sum.inr u, ?_, ?_⟩
      · intro h
        obtain ⟨a, -, ha⟩ := hpre _ h
        rcases a with x | x
        · simp only [hφl, Sum.inl.injEq] at ha
          by_cases hxu : x.val = u
          · simp only [hxu, ↓reduceIte] at ha
            exact huv ha.symm
          · simp only [hxu, ↓reduceIte] at ha
        · simp [hφr] at ha
      · intro z hzT hz
        obtain ⟨a, -, ha⟩ := hpre _ hzT
        rw [← ha] at hz ⊢
        rw [hG] at hz
        obtain ⟨p, q, hpq, hr⟩ := hz
        rcases hpq with ⟨h1, h2⟩ | ⟨h1, -⟩
        · cases h1
          rcases a with x | x
          · simp [hφl] at h2
          · simp only [hφr, Sum.inr.injEq] at h2
            subst h2
            rcases hr with hr | hr
            · simp [hφr, hr]
            · exact absurd (honly _ hr) x.prop
        · cases h1
  let T' : Finset (V ⊕ V) := insert x₀ T
  have hT'card : T'.card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem hx₀T, Finset.card_map]
  have hacyc : (G.induce (T' : Set (V ⊕ V))).IsAcyclic := by
    have hxT' : x₀ ∈ (T' : Set (V ⊕ V)) := by simp [T']
    apply acyclic_of_leaf _ ⟨x₀, hxT'⟩
    · have nb : ∀ z : (T' : Set (V ⊕ V)), G.Adj x₀ z.val → z.val = z₀ := by
        intro z hz
        rcases Finset.mem_insert.mp z.prop with h | h
        · rw [h] at hz; exact absurd hz (SimpleGraph.irrefl _)
        · exact hnb _ h hz
      intro a b ha hb
      exact Subtype.ext ((nb a ha).trans (nb b hb).symm)
    · -- the rest maps into the forest `S`
      have hmemT : ∀ z : {z : (T' : Set (V ⊕ V)) // z ∈ {y | y ≠ ⟨x₀, hxT'⟩}}, z.val.val ∈ T := by
        intro z
        rcases Finset.mem_insert.mp z.val.prop with h | h
        · exact absurd (Subtype.ext h) z.prop
        · exact h
      let g : {z : (T' : Set (V ⊕ V)) // z ∈ {y | y ≠ ⟨x₀, hxT'⟩}} →
          (S : Set ({x : V // x ≠ v} ⊕ {x : V // x ≠ v})) := fun z =>
        ⟨Classical.choose (hpre z.val.val (hmemT z)),
          (Classical.choose_spec (hpre z.val.val (hmemT z))).1⟩
      have hg : ∀ z, φ (g z).val = z.val.val := fun z =>
        (Classical.choose_spec (hpre z.val.val (hmemT z))).2
      let gh : ((G.induce (T' : Set (V ⊕ V))).induce
          {y | y ≠ ⟨x₀, hxT'⟩}) →g (G'.induce (S : Set _)) :=
        { toFun := g
          map_rel' := by
            intro a b hab
            have h' : G.Adj a.val.val b.val.val := hab
            rw [← hg a, ← hg b] at h'
            exact phi_adj adj u v cadj hc φ hφl hφr G hG G' hG' _ _ h' }
      apply IsAcyclic.comap gh _ hS
      intro a b hab
      have h1 := hg a
      have h2 := hg b
      have : g a = g b := hab
      apply Subtype.ext; apply Subtype.ext
      rw [← h1, ← h2, this]
  have := card_le_forest G T' hacyc
  omega

/-- A Hamiltonian path of the contraction gives one of `D`. -/
private lemma lift_path {V : Type} [DecidableEq V] (adj : V → V → Prop) (u v : V) (huv : u ≠ v)
    (cadj : {x : V // x ≠ v} → {x : V // x ≠ v} → Prop)
    (hc : ∀ x y, cadj x y ↔ if x.val = u then adj v y.val ∧ y.val ≠ u else adj x.val y.val)
    (hadj : adj u v) (P : List {x : V // x ≠ v}) (hnd : P.Nodup) (hch : P.IsChain cadj)
    (hall : ∀ x, x ∈ P) : ∃ Q : List V, Q.Nodup ∧ Q.IsChain adj ∧ ∀ y, y ∈ Q := by
  classical
  let g : {x : V // x ≠ v} → List V := fun x => if x.val = u then [u, v] else [x.val]
  refine ⟨P.flatMap g, ?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun x _ => ?_, ?_⟩
    · by_cases hx : x.val = u <;> simp [g, hx, huv]
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hnd)
      intro a b _ _ hab
      rw [Function.onFun, List.disjoint_left]
      intro z hza hzb
      by_cases ha : a.val = u <;> by_cases hb : b.val = u <;> simp only [g, ha, hb, ↓reduceIte,
        List.mem_cons, List.not_mem_nil, or_false] at hza hzb
      · exact hab (Subtype.ext (ha.trans hb.symm))
      · rcases hza with rfl | rfl
        · exact hb hzb.symm
        · exact b.prop hzb.symm
      · rcases hzb with rfl | rfl
        · exact ha hza.symm
        · exact a.prop hza.symm
      · exact hab (Subtype.ext (hza.symm.trans hzb))
  · have step : ∀ (L : List {x : V // x ≠ v}), L.IsChain cadj →
        (L.flatMap g).IsChain adj := by
      intro L hL
      induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.flatMap_cons, List.isChain_append]
        refine ⟨?_, ih hL.tail, ?_⟩
        · by_cases ha : a.val = u
          · simp only [g, ha, ↓reduceIte]; exact List.isChain_pair.mpr (ha ▸ hadj)
          · simp only [g, ha, ↓reduceIte]; exact List.isChain_singleton _
        · intro x hx y hy
          cases t with
          | nil => simp at hy
          | cons b t' =>
            have hab : cadj a b := (List.isChain_cons_cons.mp hL).1
            have hy' : y ∈ (g b).head? := by
              rw [List.flatMap_cons] at hy
              by_cases hb : b.val = u
              · simp only [g, hb, ↓reduceIte] at hy ⊢
                simpa using hy
              · simp only [g, hb, ↓reduceIte] at hy ⊢
                simpa using hy
            by_cases ha : a.val = u
            · rw [hc] at hab; simp only [ha, ↓reduceIte] at hab
              simp only [g, ha, ↓reduceIte, List.getLast?_cons_cons, List.getLast?_singleton,
                Option.mem_def, Option.some.injEq] at hx
              subst hx
              simp only [g, hab.2, ↓reduceIte, List.head?_cons, Option.mem_def,
                Option.some.injEq] at hy'
              subst hy'
              exact hab.1
            · rw [hc] at hab; simp only [ha, ↓reduceIte] at hab
              simp only [g, ha, ↓reduceIte, List.getLast?_singleton, Option.mem_def,
                Option.some.injEq] at hx
              subst hx
              by_cases hb : b.val = u
              · simp only [g, hb, ↓reduceIte, List.head?_cons, Option.mem_def,
                  Option.some.injEq] at hy'
                subst hy'
                exact hb ▸ hab
              · simp only [g, hb, ↓reduceIte, List.head?_cons, Option.mem_def,
                  Option.some.injEq] at hy'
                subst hy'
                exact hab
    exact step P hch
  · intro y
    rw [List.mem_flatMap]
    by_cases hyv : y = v
    · refine ⟨⟨u, huv⟩, hall _, ?_⟩
      simp [g, hyv]
    · refine ⟨⟨y, hyv⟩, hall _, ?_⟩
      by_cases hyu : y = u <;> simp [g, hyu]

end

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4.H2 := by
  intro h1 h2
  -- strong induction on the order, for every digraph
  have P : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop)
      [DecidableRel adj], (∀ v, ¬ adj v v) → Fintype.card V = n → 1 ≤ n →
      (SimpleGraph.fromRel (fun x y : V ⊕ V =>
        ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ (u = v ∨ adj u v))).largestInducedForestSize ≤
        Fintype.card V + 1 →
      ∃ P : List V, P.Nodup ∧ P.IsChain adj ∧ ∀ v, v ∈ P := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V _ _ adj _ hloop hcard hn hf
      by_cases hsmall : n ≤ 6
      · exact h1 V adj hloop (by omega) (by omega) hf
      have hbig : 6 < Fintype.card V := by omega
      by_cases hσ : ∃ σ : V → V, Function.Injective σ ∧ ∀ v, adj v (σ v)
      · obtain ⟨σ, hσi, hσa⟩ := hσ
        by_cases hdeg : ∀ v, 2 ≤ (Finset.univ.filter (fun u => adj u v)).card ∧
            2 ≤ (Finset.univ.filter (fun w => adj v w)).card
        · exact h2 V adj hloop hbig ⟨σ, hσi, hσa⟩ hdeg hf
        · obtain ⟨u, v, huv, hcase⟩ : ∃ u v, adj u v ∧
              ((∀ y, adj y v → y = u) ∨ (∀ y, adj u y → y = v)) := by
            push Not at hdeg
            obtain ⟨w, hw⟩ := hdeg
            by_cases hin : 2 ≤ (Finset.univ.filter (fun u => adj u w)).card
            · have hle : (Finset.univ.filter (fun x => adj w x)).card ≤ 1 := by
                have := hw hin; omega
              refine ⟨w, σ w, hσa w, Or.inr ?_⟩
              intro y hy
              exact Finset.card_le_one.mp hle y (by simp [hy]) (σ w) (by simp [hσa w])
            · obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.mp hσi) w
              have huw : adj u w := hu ▸ hσa u
              have hle : (Finset.univ.filter (fun x => adj x w)).card ≤ 1 := by omega
              refine ⟨u, w, huw, Or.inl ?_⟩
              intro y hy
              exact Finset.card_le_one.mp hle y (by simp [hy]) u (by simp [huw])
          have hne : u ≠ v := fun h => hloop u (h ▸ huv)
          classical
          have hcard' : Fintype.card {x : V // x ≠ v} = n - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
          have hf' := contract_forest adj u v hne hcase
            (fun x y => if x.val = u then adj v y.val ∧ y.val ≠ u else adj x.val y.val)
            (fun _ _ => Iff.rfl) _ (Bg_adj adj) _ (Bg_adj _)
          obtain ⟨Q, hQ1, hQ2, hQ3⟩ := ih (n - 1) (by omega) {x : V // x ≠ v}
            (fun x y => if x.val = u then adj v y.val ∧ y.val ≠ u else adj x.val y.val)
            (fun x => by
              show ¬ (if x.val = u then adj v x.val ∧ x.val ≠ u else adj x.val x.val)
              split_ifs with hx
              · exact fun h => h.2 hx
              · exact hloop _)
            hcard' (by omega) (by rw [hcard']; omega)
          exact lift_path adj u v hne _ (fun _ _ => Iff.rfl) huv Q hQ1 hQ2 hQ3
      · have := hall_forest adj (by omega) hσ _ (Bg_adj adj)
        omega
  intro V _ _ adj _ hloop hn hf
  exact P _ V adj hloop rfl (by omega) hf

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R4_H2_R2
