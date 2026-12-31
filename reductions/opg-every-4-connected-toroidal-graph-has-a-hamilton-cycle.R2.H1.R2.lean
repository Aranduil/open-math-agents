import OMAReductions.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R2
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R2_H1_R2

open OMA.S_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle

-- In the independent case cut the cycle at a maximum-degree vertex.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    let high := fun x => 5 ≤ (G.neighborSet x).ncard
    let split := fun x y (A S B : Finset V) =>
      (∀ z, (z ∈ A ∨ z ∈ S ∨ z ∈ B) ∧ (z ∈ A → z ∉ S ∧ z ∉ B) ∧ (z ∈ S → z ∉ B)) ∧
      S.card = 3 ∧ x ∈ A ∧ y ∈ B ∧ G.Adj x y ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = x ∧ b = y
    let path := fun (W : Finset V) s t =>
      ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.toFinset = W ∧
        L.head? = some s ∧ L.getLast? = some t
    IsKVertexConnected G 4 → IsToroidal G → 9 ≤ Fintype.card V →
    (∀ v, 4 ≤ (G.neighborSet v).ncard) → (∃ v, (G.neighborSet v).ncard = 4) →
    (∀ x y, G.Adj x y → ∃ A S B, split x y A S B) →
    (∀ x y, G.Adj x y → high x → ¬ high y) →
    ∀ z, (∀ w, (G.neighborSet w).ncard ≤ (G.neighborSet z).ncard) →
      ∃ s t, G.Adj z s ∧ G.Adj t z ∧ path (Finset.univ.erase z) s t

-- Across a smallest side, allow either two or four runs of the cycle.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    let high := fun x => 5 ≤ (G.neighborSet x).ncard
    let split := fun x y (A S B : Finset V) =>
      (∀ z, (z ∈ A ∨ z ∈ S ∨ z ∈ B) ∧ (z ∈ A → z ∉ S ∧ z ∉ B) ∧ (z ∈ S → z ∉ B)) ∧
      S.card = 3 ∧ x ∈ A ∧ y ∈ B ∧ G.Adj x y ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = x ∧ b = y
    let path := fun (W : Finset V) s t =>
      ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.toFinset = W ∧
        L.head? = some s ∧ L.getLast? = some t
    IsKVertexConnected G 4 → IsToroidal G → 9 ≤ Fintype.card V →
    (∀ v, 4 ≤ (G.neighborSet v).ncard) → (∃ v, (G.neighborSet v).ncard = 4) →
    (∀ x y, G.Adj x y → ∃ A S B, split x y A S B) →
    ∀ x y A S B, high x → high y → split x y A S B →
      (∀ u v C T D, high u → high v → split u v C T D → A.card ≤ C.card) →
      (∀ a ∈ A, ∀ b ∈ A, G.Adj a b → high a → ¬ high b) →
      2 ≤ A.card → A.card ≤ B.card →
      (∃ U : Finset V, U ⊆ S ∧
        ∃ p ∈ A, ∃ q ∈ A, ∃ s ∈ insert y S, ∃ t ∈ insert y S,
          path (A ∪ U) p q ∧ path (B ∪ (S \ U)) s t ∧ G.Adj q s ∧ G.Adj t p) ∨
      (∃ s t u, S = {s, t, u} ∧
        ∃ L M N P : Finset V, Disjoint L N ∧ L ∪ N = A ∧ Disjoint M P ∧ M ∪ P = B ∪ S ∧
          ∃ p q r, path L x p ∧ path M s t ∧ path N q r ∧ path P u y ∧
            G.Adj p s ∧ G.Adj t q ∧ G.Adj r u)

section

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private def Tri (A S B : Finset V) : Prop :=
  ∀ z, (z ∈ A ∨ z ∈ S ∨ z ∈ B) ∧ (z ∈ A → z ∉ S ∧ z ∉ B) ∧ (z ∈ S → z ∉ B)

private def Split (G : SimpleGraph V) (x y : V) (A S B : Finset V) : Prop :=
  Tri A S B ∧ S.card = 3 ∧ x ∈ A ∧ y ∈ B ∧ G.Adj x y ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = x ∧ b = y

private def High (G : SimpleGraph V) (x : V) : Prop := 5 ≤ (G.neighborSet x).ncard

private def PathOn (G : SimpleGraph V) (W : Finset V) (s t : V) : Prop :=
  ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.toFinset = W ∧
    L.head? = some s ∧ L.getLast? = some t

variable {A S B C T D : Finset V} {x y u v : V}

omit [DecidableEq V] in
private lemma flipSplit (h : Split G x y A S B) : Split G y x B S A := by
  obtain ⟨part, size, hx, hy, e, cross⟩ := h
  refine ⟨fun z => ?_, size, hy, hx, e.symm, fun a ha b hb f => ?_⟩
  · have := part z
    grind only
  · exact (cross b hb a ha f.symm).symm

private lemma joinPath (h : PathOn G A x y) (k : PathOn G B u v)
    (d : Disjoint A B) (e : G.Adj y u) : PathOn G (A ∪ B) x v := by
  obtain ⟨l, hl, cl, sl, fl, gl⟩ := h
  obtain ⟨r, hr, cr, sr, fr, gr⟩ := k
  have nl : l ≠ [] := by rintro rfl; simp at fl
  have nr : r ≠ [] := by rintro rfl; simp at gr
  refine ⟨l ++ r, hl.append hr ?_, cl.append cr ?_, ?_, ?_, ?_⟩
  · intro z hz hz'
    exact Finset.disjoint_left.mp d (sl ▸ List.mem_toFinset.mpr hz)
      (sr ▸ List.mem_toFinset.mpr hz')
  · simpa [gl, fr] using e
  · simp [sl, sr]
  · exact (List.head?_append_of_ne_nil _ nl).trans fl
  · exact (List.getLast?_append_of_ne_nil _ nr).trans gr

variable [Fintype V]

private lemma isHamiltonian_of_full_cycle {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : List V} (h3 : 3 ≤ Fintype.card V)
    (hClen : C.length = Fintype.card V) (hCnd : C.Nodup) (hCch : C.IsChain G.Adj)
    (hCclose : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega))) :
    G.IsHamiltonian := by
  let m : ℕ := Fintype.card V - 2
  have hm : m + 2 = Fintype.card V := by omega
  let f : Fin (m + 2) → V := fun i => C[i.1]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hnd_get := List.nodup_iff_injective_getElem.mp hCnd
    have heq := congrArg Fin.val
      (hnd_get (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij)
    exact Fin.ext (by dsimp only at heq; exact heq)
  have hf_adj : ∀ a : Fin (m + 2),
      G.Adj (f a) (f ⟨(a.1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩) := by
    intro a
    dsimp only [f]
    by_cases hlast : a.1 + 1 = m + 2
    · have hmod0 : (a.1 + 1) % (m + 2) = 0 := by rw [hlast, Nat.mod_self]
      have h1 : C[a.1]'(by omega) = C[C.length - 1]'(by omega) := by congr 1; omega
      have h2 : C[(a.1 + 1) % (m + 2)]'(by have := Nat.mod_lt (a.1 + 1) (by omega : 0 < m + 2); omega) =
          C[0]'(by omega) := by congr 1
      rw [h1, h2]
      exact hCclose
    · have hmod1 : (a.1 + 1) % (m + 2) = a.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hch_get := List.isChain_iff_getElem.mp hCch
      have h2 : C[(a.1 + 1) % (m + 2)]'(by have := Nat.mod_lt (a.1 + 1) (by omega : 0 < m + 2); omega) =
          C[a.1 + 1]'(by omega) := by congr 1
      rw [h2]
      exact hch_get a.1 (by omega)
  have hstep : ∀ a b : Fin (m + 2), b - a = 1 → G.Adj (f a) (f b) := by
    intro a b hab
    have hba : b = a + 1 := sub_eq_iff_eq_add'.mp hab
    have hb_eq : b = ⟨(a.1 + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
      rw [hba]
      apply Fin.ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
    rw [hb_eq]
    exact hf_adj a
  have hcopy : SimpleGraph.IsContained (SimpleGraph.cycleGraph (m + 2)) G :=
    ⟨⟨⟨f, fun {a b} hab => (SimpleGraph.cycleGraph_adj.mp hab).elim
      (fun h => G.symm.symm _ _ (hstep b a h)) (hstep a b)⟩, hf_inj⟩⟩
  obtain ⟨v, c, hc, hlen⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega)).mp hcopy
  exact fun _ => ⟨v, c,
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, hlen.trans hm⟩⟩

private lemma closePath {H : SimpleGraph V} (le : G ≤ H) (n : 9 ≤ Fintype.card V)
    (p : PathOn G Finset.univ x y) (e : G.Adj y x) : H.IsHamiltonian := by
  obtain ⟨l, nd, ch, full, first, last⟩ := p
  have len : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup nd, full, Finset.card_univ]
  have ne : l ≠ [] := by rintro rfl; simp at first
  rw [List.head?_eq_some_head ne, List.head_eq_getElem, Option.some.injEq] at first
  rw [List.getLast?_eq_some_getLast ne, List.getLast_eq_getElem, Option.some.injEq] at last
  apply isHamiltonian_of_full_cycle (by omega) len nd
  · exact ch.imp (fun _ _ h => le h)
  · rw [last, first]
    exact le e

omit [DecidableEq V] [Fintype V] in
private lemma torus_subgraph {H : SimpleGraph V} (le : G ≤ H) (h : IsToroidal H) :
    IsToroidal G := by
  obtain ⟨pos, arc, hp, ha, he, hv, hd⟩ := h
  let i : G.edgeSet → H.edgeSet := Set.inclusion (SimpleGraph.edgeSet_mono le)
  exact ⟨pos, arc ∘ i, hp, fun e => ha (i e), fun e => he (i e), fun e => hv (i e),
    fun e f hne => hd (i e) (i f) (fun eq => hne (Set.inclusion_injective (SimpleGraph.edgeSet_mono le) eq))⟩

-- A walk between opposite sides must cross while avoiding the deleted vertices.
omit [DecidableEq V] in
private lemma crossing (conn : IsKVertexConnected G 4) (hs : S.card < 4)
    (hx : x ∉ S) (hy : y ∉ S) (ax : x ∈ A) (ay : y ∉ A) :
    ∃ a ∈ A, a ∉ S ∧ ∃ b ∉ A, b ∉ S ∧ G.Adj a b := by
  let K := G.induce ((S : Set V)ᶜ)
  have aux : ∀ {c d} (_ : K.Walk c d), c.val ∈ A → d.val ∉ A →
      ∃ a ∈ A, a ∉ S ∧ ∃ b ∉ A, b ∉ S ∧ G.Adj a b := by
    intro c d w
    induction w with
    | nil => exact fun h hn => (hn h).elim
    | @cons a b _ e _ ih =>
      intro ha hd
      by_cases hb : b.val ∈ A
      · exact ih hb hd
      · exact ⟨a, ha, a.property, b, hb, b.property, e⟩
  obtain ⟨w⟩ := conn.2 S hs ⟨x, hx⟩ ⟨y, hy⟩
  exact aux w ax ay

private lemma barrier (conn : IsKVertexConnected G 4)
    (ax : x ∈ A) (xs : x ∉ S) (xy : x ≠ y)
    (au : u ∉ A) (us : u ∉ S) (uy : u ≠ y)
    (exit : ∀ a ∈ A, ∀ b ∉ A, b ∉ S → G.Adj a b → b = y) :
    3 ≤ S.card := by
  by_contra! h
  have small : (insert y S).card < 4 := by
    have := Finset.card_insert_le y S
    omega
  obtain ⟨a, ha, _, b, hb, bs, e⟩ := crossing conn small
    (by simpa using And.intro xy xs : x ∉ insert y S)
    (by simpa using And.intro uy us : u ∉ insert y S) ax au
  simp only [Finset.mem_insert, not_or] at bs
  exact bs.1 (exit a ha b hb bs.2 e)

private lemma otherSide (part : Tri A S B) (cross : ∀ b ∈ B, G.Adj x b → b = y)
    (high : S.card + 1 < (G.neighborSet x).ncard) :
    ∃ z ∈ A, z ≠ x := by
  by_contra! alone
  have sub : G.neighborSet x ⊆ ↑(insert y S) := by
    intro b hb
    change G.Adj x b at hb
    rcases (part b).1 with ha | hs | hB
    · exact (hb.ne (alone b ha).symm).elim
    · exact Finset.mem_insert_of_mem hs
    · exact Finset.mem_insert.mpr (.inl (cross b hB hb))
  have k := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset] at k
  have := Finset.card_insert_le y S
  omega

private lemma makeSplit (conn : IsKVertexConnected G 4)
    (deg : ∀ z, 4 ≤ (G.neighborSet z).ncard)
    (part : Tri A S B) (small : S.card < 4) (hx : x ∈ A) (hy : y ∈ B)
    (e : G.Adj x y) (cross : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → a = x ∧ b = y) :
    Split G x y A S B := by
  refine ⟨part, ?_, hx, hy, e, cross⟩
  by_contra h
  obtain ⟨z, hz, ne⟩ := otherSide part (y := y) (x := x)
    (fun b hb f => (cross x hx b hb f).2) (by have := deg x; omega)
  have rev : Tri B S A := by
    intro w
    have := part w
    grind only
  have k := barrier conn (S := S) hy ((rev y).2.1 hy).1 e.ne.symm
    ((part z).2.1 hz).2 ((part z).2.1 hz).1 ne (by
      intro b hb a ha hs f
      have hA : a ∈ A := by have := part a; grind only
      exact (cross a hA b hb f.symm).1)
  omega

omit [DecidableEq V] in
private lemma critical (conn : IsKVertexConnected G 4)
    (deg : ∀ z, 4 ≤ (G.neighborSet z).ncard) (e : G.Adj x y)
    (fail : ¬ IsKVertexConnected (G.deleteEdges {s(x, y)}) 4) :
    ∃ A S B, Split G x y A S B := by
  classical
  let H := G.deleteEdges {s(x, y)}
  have bad : ¬ ∀ S : Finset V, S.card < 4 → (H.induce (S : Set V)ᶜ).Connected :=
    fun h => fail ⟨conn.1, h⟩
  push Not at bad
  obtain ⟨S, small, disc⟩ := bad
  let K := H.induce (S : Set V)ᶜ
  have broken : ¬ ∀ a b, K.Reachable a b :=
    fun h => disc { preconnected := h, nonempty := (conn.2 S small).nonempty }
  push Not at broken
  obtain ⟨a, b, ab⟩ := broken
  let A := Finset.univ.filter fun z => ∃ h : z ∉ S, K.Reachable a ⟨z, h⟩
  let B := Finset.univ \ (A ∪ S)
  have spec (z : V) : z ∈ A ↔ ∃ h : z ∉ S, K.Reachable a ⟨z, h⟩ := by simp [A]
  have part : Tri A S B := by
    intro z
    have dis : z ∈ A → z ∉ S := fun hz => ((spec z).mp hz).choose
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union]
    grind only
  have out (c) (hc : c ∈ A) (d) (hd : d ∈ B) (edge : G.Adj c d) :
      c = x ∧ d = y ∨ c = y ∧ d = x := by
    obtain ⟨hcS, reach⟩ := (spec c).mp hc
    have dd := part d
    have ds : d ∉ S := by grind only
    apply Sym2.eq_iff.mp
    by_contra ne
    have f : K.Adj ⟨c, hcS⟩ ⟨d, ds⟩ := by
      change (G.deleteEdges {s(x, y)}).Adj c d
      exact SimpleGraph.deleteEdges_adj.mpr ⟨edge, fun h => ne (Set.mem_singleton_iff.mp h)⟩
    exact (dd.2.1 ((spec d).mpr ⟨ds, reach.trans f.reachable⟩)).2 hd
  have ha : a.val ∈ A := (spec _).mpr ⟨a.property, SimpleGraph.Reachable.rfl⟩
  have hb : b.val ∉ A := fun h => ab ((spec _).mp h).choose_spec
  obtain ⟨c, hc, _, d, hd, ds, edge⟩ :=
    crossing conn small (x := a.val) (y := b.val) a.property b.property ha hb
  have hB : d ∈ B := by have := part d; grind only
  rcases out c hc d hB edge with ⟨cx, dy⟩ | ⟨cy, dx⟩
  · subst x y
    refine ⟨A, S, B, makeSplit conn deg part small hc hB e ?_⟩
    intro i hi j hj f
    have := out i hi j hj f
    have := (part d).2.1
    grind only
  · subst x y
    have rev : Tri B S A := by
      intro w
      have := part w
      grind only
    refine ⟨B, S, A, makeSplit conn deg rev small hB hc e ?_⟩
    intro i hi j hj f
    have := out j hj i hi f.symm
    have := (part d).2.1
    grind only

private lemma min_degree_of_isKVertexConnected {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hconn : IsKVertexConnected G k) :
    ∀ v : V, k ≤ G.degree v := by
  intro v
  by_contra hlt
  push Not at hlt
  let S : Finset V := G.neighborFinset v
  have hScard : S.card < k := by
    simpa [S, SimpleGraph.card_neighborFinset_eq_degree] using hlt
  have hv_not_S : v ∉ S := by
    simp [S, SimpleGraph.mem_neighborFinset]
  have hcard_ins : (insert v S).card < Fintype.card V := by
    rw [Finset.card_insert_of_notMem hv_not_S]
    have := hconn.1
    omega
  have hne_univ : insert v S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ] at hcard_ins
    omega
  have hex_u : ∃ u : V, u ∉ insert v S := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext u
    simp [hall u]
  rcases hex_u with ⟨u, hu_not⟩
  have hu_ne : u ≠ v := fun h => hu_not (h ▸ Finset.mem_insert_self v S)
  have hu_not_S : u ∉ S := fun h => hu_not (Finset.mem_insert_of_mem h)
  have hind := hconn.2 S hScard
  have hv_c : v ∈ (S : Set V)ᶜ := by simpa using hv_not_S
  have hu_c : u ∈ (S : Set V)ᶜ := by simpa using hu_not_S
  rcases hind ⟨v, hv_c⟩ ⟨u, hu_c⟩ with ⟨w⟩
  cases w with
  | nil => exact hu_ne rfl
  | @cons _ x _ hadj _ =>
    have hx_not_S : x.1 ∉ S := fun h => x.2 (Finset.mem_coe.mpr h)
    have hvx : G.Adj v x.1 := hadj
    exact hx_not_S ((SimpleGraph.mem_neighborFinset G v x.1).mpr hvx)

private lemma ncard_neighborSet_eq_degree {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  simpa [SimpleGraph.coe_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree] using
    (Set.ncard_coe_finset (G.neighborFinset v))


private lemma minimum {α : Type} (P : α → Prop) (f : α → ℕ) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have h' : ∃ n, ∃ a, P a ∧ f a = n := by
    obtain ⟨a, ha⟩ := h
    exact ⟨_, a, ha, rfl⟩
  obtain ⟨a, ha, eq⟩ := Nat.find_spec h'
  exact ⟨a, ha, fun b hb => eq.trans_le (Nat.find_min' h' ⟨b, hb, rfl⟩)⟩

omit [DecidableEq V] in
private lemma minimizeGraph (conn : IsKVertexConnected G 4) :
    ∃ H ≤ G, IsKVertexConnected H 4 ∧
      (∀ z, 4 ≤ (H.neighborSet z).ncard) ∧
      ∀ x y, H.Adj x y → ∃ A S B, Split H x y A S B := by
  classical
  obtain ⟨H, ⟨le, hc⟩, best⟩ := minimum
    (fun H : SimpleGraph V => H ≤ G ∧ IsKVertexConnected H 4)
    (fun H => H.edgeSet.ncard) ⟨G, le_rfl, conn⟩
  have deg (z : V) : 4 ≤ (H.neighborSet z).ncard := by
    rw [ncard_neighborSet_eq_degree]
    exact min_degree_of_isKVertexConnected hc z
  refine ⟨H, le, hc, deg, fun x y e => critical hc deg e ?_⟩
  intro ok
  have lt : H.deleteEdges {s(x, y)} < H := by
    refine (H.deleteEdges_le _).lt_of_ne fun eq => ?_
    have he : (H.deleteEdges {s(x, y)}).Adj x y := by rw [eq]; exact e
    simp at he
  exact (Set.ncard_lt_ncard (SimpleGraph.edgeSet_strict_mono lt)).not_ge
    (best _ ⟨lt.le.trans le, ok⟩)

private def Best (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ u v C T D, High G u → High G v → Split G u v C T D → A.card ≤ C.card

private lemma extra (s : Split G x y A S B) (hx : High G x) : ∃ z ∈ A, z ≠ x := by
  apply otherSide s.1 (x := x) (y := y)
  · exact fun b hb e => (s.2.2.2.2.2 x s.2.2.1 b hb e).2
  · rw [s.2.1]
    exact hx

-- The two opposite corners have boundary sets of total size six.
private lemma corner (conn : IsKVertexConnected G 4) (best : Best G A)
    (s : Split G x y A S B) (t : Split G u v C T D)
    (hu : High G u) (hv : High G v) (ua : u ∈ A) (va : v ∈ A) (xd : x ∉ D) :
    False := by
  obtain ⟨w, wc, wu⟩ := extra t hu
  have lower := best u v C T D hu hv t
  obtain ⟨p, size, xa, yb, _, ab⟩ := s
  obtain ⟨q, len, uc, vd, uv, cd⟩ := t
  let P := A ∩ D
  let R := (S \ C) ∪ (T ∩ A)
  let Q := B ∩ C
  let F := (T \ A) ∪ (S ∩ C)
  have vp : v ∈ P := Finset.mem_inter.mpr ⟨va, vd⟩
  have up : u ∉ P := fun h => ((q u).2.1 uc).2 (Finset.mem_inter.mp h).2
  have away (z) (zc : z ∈ C) : z ∉ P ∧ z ∉ R := by
    have := q z
    simp only [P, R, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    grind only
  have sep (z) (hz : z ∈ P) : z ∉ R := by
    obtain ⟨za, zd⟩ := Finset.mem_inter.mp hz
    have := p z
    have := q z
    simp only [R, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
    grind only
  have cut (a) (ha : a ∈ P) (b) (hb : b ∉ P) (br : b ∉ R) (e : G.Adj a b) :
      a = v ∧ b = u := by
    obtain ⟨aa, ad⟩ := Finset.mem_inter.mp ha
    have nb : b ∉ B := fun bb => xd ((ab a aa b bb e).1 ▸ ad)
    have bc : b ∈ C := by
      have := p b
      have := q b
      simp only [P, R, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hb br
      grind only
    exact (cd b bc a ad e.symm).symm
  have large : 4 ≤ R.card := by
    have ge := barrier conn vp (sep v vp) uv.ne.symm (away w wc).1 (away w wc).2 wu
      (fun a ha b hb br e => (cut a ha b hb br e).2)
    by_contra! small
    let L := Finset.univ \ (P ∪ R)
    have part : Tri P R L := by
      intro z
      have := sep z
      simp only [L, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union]
      grind only
    have ul : u ∈ L := by simp [L, up, (away u uc).2]
    have le := best v u P R L hv hu ⟨part, by omega, vp, ul, uv.symm, by
      intro a ha b hb e
      have h := (Finset.mem_sdiff.mp hb).2
      exact cut a ha b (fun k => h (Finset.mem_union_left _ k))
        (fun k => h (Finset.mem_union_right _ k)) e⟩
    exact (Finset.card_lt_card (show P ⊂ A from
      ⟨Finset.inter_subset_left, fun sub => up (sub ua)⟩)).not_ge le
  have rcard : R.card = (S \ C).card + (T ∩ A).card := by
    apply Finset.card_union_of_disjoint
    exact Finset.disjoint_left.mpr fun z h k =>
      ((p z).2.1 (Finset.mem_inter.mp k).2).1 (Finset.mem_sdiff.mp h).1
  have fcard : F.card = (T \ A).card + (S ∩ C).card := by
    apply Finset.card_union_of_disjoint
    exact Finset.disjoint_left.mpr fun z h k =>
      ((q z).2.1 (Finset.mem_inter.mp k).2).1 (Finset.mem_sdiff.mp h).1
  have rs := Finset.card_sdiff_add_card_inter S C
  have ft := Finset.card_sdiff_add_card_inter T A
  have small : F.card < 3 := by omega
  have empty (z) (zb : z ∈ B) (zc : z ∈ C) : False := by
    have zq : z ∈ Q := Finset.mem_inter.mpr ⟨zb, zc⟩
    have zf : z ∉ F := by
      have := p z
      have := q z
      simp only [F, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      grind only
    have zx : z ≠ x := fun eq => ((p z).2.1 (eq.symm ▸ xa)).2 zb
    have vq : v ∉ Q := fun h => ((p v).2.1 va).2 (Finset.mem_inter.mp h).1
    have vf : v ∉ F := by
      have := p v
      simp only [F, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      grind only
    refine small.not_ge (barrier conn zq zf zx vq vf (fun eq => xd (eq ▸ vd)) ?_)
    intro a ha b hb bf e
    obtain ⟨ba, ca⟩ := Finset.mem_inter.mp ha
    have nd : b ∉ D := fun bd => ((p u).2.1 ua).2 ((cd a ca b bd e).1 ▸ ba)
    have ba' : b ∈ A := by
      have := p b
      have := q b
      simp only [Q, F, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union] at hb bf
      grind only
    exact (ab b ba' a ba e.symm).1
  have sub : C \ A ⊆ S ∩ C := by
    intro z hz
    obtain ⟨zc, za⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_inter.mpr ⟨((p z).1.resolve_left za).resolve_right
      (fun zb => empty z zb zc), zc⟩
  have sub' : T ∩ A ⊆ A \ C := by
    intro z hz
    obtain ⟨zt, za⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_sdiff.mpr ⟨za, fun zc => ((q z).2.1 zc).1 zt⟩
  have l := Finset.card_le_card sub
  have r := Finset.card_le_card sub'
  have ca := Finset.card_sdiff_add_card_inter C A
  rw [Finset.inter_comm C A] at ca
  have ac := Finset.card_sdiff_add_card_inter A C
  omega

private lemma assembleTwo {H : SimpleGraph V} (le : G ≤ H) (n : 9 ≤ Fintype.card V)
    (part : Tri A S B) {U : Finset V} (sub : U ⊆ S)
    (h : PathOn G (A ∪ U) x y) (k : PathOn G (B ∪ (S \ U)) u v)
    (e : G.Adj y u) (f : G.Adj v x) : H.IsHamiltonian := by
  have d : Disjoint (A ∪ U) (B ∪ (S \ U)) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have := part z
    have imp : z ∈ U → z ∈ S := fun h => sub h
    simp only [Finset.mem_union, Finset.mem_sdiff] at hz hz'
    grind only
  have full : (A ∪ U) ∪ (B ∪ (S \ U)) = Finset.univ := by
    ext z
    have := part z
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ]
    grind only
  have path := joinPath h k d e
  rw [full] at path
  exact closePath le n path f

private lemma assembleFour {H : SimpleGraph V} (le : G ≤ H) (n : 9 ≤ Fintype.card V)
    (part : Tri A S B) {L M N P : Finset V} (ln : Disjoint L N) (a : L ∪ N = A)
    (mp : Disjoint M P) (b : M ∪ P = B ∪ S) {p q r s t : V}
    (h : PathOn G L x p) (k : PathOn G M s t) (i : PathOn G N q r)
    (j : PathOn G P u y) (e : G.Adj p s) (f : G.Adj t q)
    (g : G.Adj r u) (c : G.Adj y x) : H.IsHamiltonian := by
  have info (z : V) : (z ∈ L ∨ z ∈ M ∨ z ∈ N ∨ z ∈ P) ∧
      (z ∈ L → z ∉ M) ∧ (z ∈ N → z ∉ P) ∧
      (z ∈ L ∨ z ∈ M → z ∉ N ∧ z ∉ P) := by
    have ha : z ∈ L ∪ N ↔ z ∈ A := by rw [a]
    have hb : z ∈ M ∪ P ↔ z ∈ B ∪ S := by rw [b]
    have hl : z ∈ L → z ∉ N := fun h => Finset.disjoint_left.mp ln h
    have hm : z ∈ M → z ∉ P := fun h => Finset.disjoint_left.mp mp h
    have := part z
    simp only [Finset.mem_union] at ha hb
    grind only
  have lm := joinPath h k (Finset.disjoint_left.mpr fun z => (info z).2.1) e
  have np := joinPath i j (Finset.disjoint_left.mpr fun z => (info z).2.2.1) g
  have d : Disjoint (L ∪ M) (N ∪ P) := by
    apply Finset.disjoint_left.mpr
    intro z hz
    simpa only [Finset.mem_union, not_or] using (info z).2.2.2 (Finset.mem_union.mp hz)
  have full : (L ∪ M) ∪ (N ∪ P) = Finset.univ := by
    ext z
    simpa only [Finset.mem_union, Finset.mem_univ, iff_true, or_assoc] using (info z).1
  have path := joinPath lm np d f
  rw [full] at path
  exact closePath le n path c

end

theorem main : H1 → H2 → OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R2.H1 := by
  intro one two V inst eq G conn tor n _ low _
  classical
  obtain ⟨H, le, hc, deg, crit⟩ := minimizeGraph conn
  have ht := torus_subgraph le tor
  obtain ⟨w, hw⟩ := low
  have lowH : ∃ z, (H.neighborSet z).ncard = 4 :=
    ⟨w, le_antisymm ((Set.ncard_le_ncard
      (show H.neighborSet w ⊆ G.neighborSet w from fun _ h => le h)).trans_eq hw) (deg w)⟩
  by_cases clean : ∀ x y, H.Adj x y → High H x → ¬ High H y
  · obtain ⟨z, _, top⟩ := Finset.exists_max_image Finset.univ
      (fun z => (H.neighborSet z).ncard) ⟨w, Finset.mem_univ _⟩
    obtain ⟨s, t, e, f, p⟩ := one V H hc ht n deg lowH crit clean z
      (fun a => top a (Finset.mem_univ _))
    have single : PathOn H {z} z z := ⟨[z], by simp⟩
    have d : Disjoint ({z} : Finset V) (Finset.univ.erase z) := by simp
    have path := joinPath single p d e
    rw [Finset.singleton_union, Finset.insert_erase (Finset.mem_univ _)] at path
    exact closePath le n path f
  push Not at clean
  let candidate := fun A : Finset V =>
    ∃ x y S B, High H x ∧ High H y ∧ Split H x y A S B
  have ex : ∃ A, candidate A := by
    obtain ⟨x, y, e, hx, hy⟩ := clean
    obtain ⟨A, S, B, cut⟩ := crit x y e
    exact ⟨A, x, y, S, B, hx, hy, cut⟩
  obtain ⟨A, ⟨x, y, S, B, hx, hy, cut⟩, minA⟩ := minimum candidate Finset.card ex
  have best : Best H A :=
    fun a b C T D ha hb sp => minA C ⟨a, b, T, D, ha, hb, sp⟩
  have localClean : ∀ a ∈ A, ∀ b ∈ A, H.Adj a b → High H a → ¬ High H b := by
    intro a ha b hb e hi hj
    obtain ⟨C, T, D, sp⟩ := crit a b e
    by_cases xd : x ∈ D
    · exact corner hc best cut (flipSplit sp) hj hi hb ha
        (fun xc => ((sp.1 x).2.1 xc).2 xd)
    · exact corner hc best cut sp hi hj ha hb xd
  obtain ⟨z, hz, ne⟩ := extra cut hx
  have big : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨z, hz, x, cut.2.2.1, ne⟩
  have bal := best y x B S A hy hx (flipSplit cut)
  rcases two V H hc ht n deg lowH crit x y A S B hx hy cut best localClean big bal with
    ⟨U, sub, p, _, q, _, s, _, t, _, h, k, e, f⟩ |
    ⟨s, t, u, _, L, M, N, P, ln, a, mp, b, p, q, r, h, k, i, j, e, f, g⟩
  · exact assembleTwo le n cut.1 sub h k e f
  · exact assembleFour le n cut.1 ln a mp b h k i j e f g cut.2.2.2.2.1.symm

end OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R2_H1_R2
