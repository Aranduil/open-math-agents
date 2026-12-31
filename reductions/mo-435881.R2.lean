import OMAStatements.S_mo_435881

/-!
# Triangle-free graphs by edge count: two tail bounds by path deletion

Reduction mo-435881.R2 by minimumnz. Question by abacaba at
https://mathoverflow.net/questions/435881 (labelled graphs, as confirmed
in the comments). Catalogue statement by Sudharsan Rajendiran.

Write F_m for f n m. The main reusable results in TriangleLayer are:

* switch counts an ordered path v-u-x by deleting ux. Its image is an
  ordered edge uv and an isolated vertex x in the marked triple. If v,x
  have another common neighbour, also charge the reversed orientation vu.
  The two kinds of charges do not collide. The first permits a new edge
  from x to the first endpoint, the second forbids it.
* transfer bounds three consecutive coefficients. In particular, with
  j = m+1 it implies
  (8j² - 2nj - n²(n-1)) F_j + 2n(j+1) F_(j+1) ≤ (2n²m - 8m²) F_m.
  The proof works over naturals with all negative terms moved across.
* dense gives the polynomial threshold for descent. In particular
  dense_line gives descent for 8m ≥ n² + 5n.
* sparse proves ascent when 6m+n+4 ≤ n² and
  16(n-2)m(m-1) ≤ (n²-n-2m)². This reaches order n^(3/2).
  linear_prefix and edge_tail retain both cutoffs of the first reduction.

For n = 100 the combined tests cover increases through m = 238 and
decreases from m = 1309. The first reduction gave 98 and 1667.
The remaining questions separate strict local minima from flat valleys.
The converse is proved too. Neither residual claim is assumed as a fact.

The first reduction is by jh005479-sudo. See also the informal notes by
bing2572770813-cell on star switches and stronger large-order sparse bounds.
The degree-square lemma is adapted from Balllvin. Reused declarations
have source links below.
-/

namespace TriangleLayer
open Finset SimpleGraph Classical
open OMA.S_mo_435881

theorem rows {α β : Type*} [Fintype α] [Fintype β] (p : α × β → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ x, (univ.filter fun y => p (x,y)).card := by
  rw [card_filter, ← univ_product_univ, sum_product]
  apply sum_congr rfl
  intro x _
  rw [card_filter]

/-- Ordered edges are the sum of the degrees. -/
theorem darts {n : ℕ} (G : SimpleGraph (Fin n)) :
    (univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2)).card = 2 * G.edgeFinset.card := by
  rw [rows, ← G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro u _
  rw [← G.card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- The sum of squared degrees counts all ordered pairs of neighbours,
including pairs with equal endpoints. -/
theorem wedges {n : ℕ} (G : SimpleGraph (Fin n)) :
    (univ.filter (fun z : Fin n × Fin n × Fin n => G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ z.2.1 ≠ z.2.2)).card + 2 * G.edgeFinset.card =
      ∑ u, (G.degree u)^2 := by
  rw [rows, ← G.sum_degrees_eq_twice_card_edges, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  let p : Fin n × Fin n → Prop := fun z => G.Adj u z.1 ∧ G.Adj u z.2
  let s := univ.filter p
  have hdiag : (s.filter fun z => ¬ z.1 ≠ z.2).card = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    have h : (s.filter fun z => ¬ z.1 ≠ z.2) =
        (G.neighborFinset u).image (fun v => (v,v)) := by
      ext ⟨v,w⟩
      simp only [s, p, mem_filter, mem_univ, true_and, not_not, mem_image,
        mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h, _⟩, rfl⟩
        exact ⟨v, h, rfl, rfl⟩
      · rintro ⟨x,h,rfl,rfl⟩
        exact ⟨⟨h,h⟩,rfl⟩
    rw [h, card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
  have hs : s.card = G.degree u ^ 2 := by
    have h : s = G.neighborFinset u ×ˢ G.neighborFinset u := by
      ext ⟨x,y⟩
      simp [s, p]
    rw [h, card_product, card_neighborFinset_eq_degree, pow_two]
  have h := card_filter_add_card_filter_not (s := s) (fun z => z.1 ≠ z.2)
  rw [hdiag, hs] at h
  simpa only [s, p, filter_filter, and_assoc] using h

-- Degree-square estimate by Balllvin, with the ambient type made explicit and named arguments for this Mathlib version.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c8631bb2ee67dd88fda8d492e703a863c008633/reductions/opg-odd-cycle-transversal-in-triangle-free-graphs.R1.H2.R1.lean#L188-L192 (via LTS Wiki)
theorem four_mul_sq_edges_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * G.edgeFinset.card ^ 2 ≤ Fintype.card V * ∑ u : V, (G.degree u) ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun u : V => G.degree u)
  rw [G.sum_degrees_eq_twice_card_edges, Finset.card_univ, Nat.cast_id] at hcs
  linarith

theorem no_triangle {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.CliqueFree 3)
    {u v x : Fin n} (hu : G.Adj u v) (hx : G.Adj u x) : ¬ G.Adj v x :=
  fun h => ht {u,v,x} (is3Clique_triple_iff.mpr ⟨hu,hx,h⟩)

/-- For each ordered edge, the vertices isolated from both endpoints are
exactly the complement of their disjoint neighbourhoods. -/
theorem free_vertices {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.CliqueFree 3)
    {u v : Fin n} (h : G.Adj u v) :
    (univ.filter fun x => ¬ G.Adj u x ∧ ¬ G.Adj v x).card + (G.degree u + G.degree v) = n := by
  have hd : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact no_triangle ht h ((G.mem_neighborFinset _ _).mp hx) ((G.mem_neighborFinset _ _).mp hy)
  have he : (univ.filter fun x => ¬ G.Adj u x ∧ ¬ G.Adj v x) =
      univ \ (G.neighborFinset u ∪ G.neighborFinset v) := by
    ext x
    simp [not_or]
  rw [he, ← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
    ← card_union_of_disjoint hd, card_sdiff_add_card_eq_card (subset_univ _), card_univ,
    Fintype.card_fin]

theorem weighted_darts {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ u, ∑ v, if G.Adj u v then G.degree u else 0) = ∑ u, G.degree u ^ 2 := by
  apply sum_congr rfl
  intro u _
  rw [← sum_filter, ← neighborFinset_eq_filter, sum_const,
    card_neighborFinset_eq_degree, nsmul_eq_mul, Nat.cast_id, pow_two]

/-- Exact count of ordered triples that span just their first edge. -/
theorem singles {n : ℕ} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3) :
    (univ.filter (fun z : Fin n × Fin n × Fin n => G.Adj z.1 z.2.1 ∧ ¬ G.Adj z.1 z.2.2 ∧ ¬ G.Adj z.2.1 z.2.2)).card + 2 * (∑ u, G.degree u ^ 2) =
      n * (2 * G.edgeFinset.card) := by
  have hrev : (∑ u, ∑ v, if G.Adj u v then G.degree v else 0) = ∑ u, G.degree u ^ 2 := by
    rw [sum_comm, ← weighted_darts G]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj u v
    · simp [h, h.symm]
    · simp [h, show ¬ G.Adj v u from fun a => h a.symm]
  rw [rows, two_mul, ← congrArg₂ (· + ·) (weighted_darts G) hrev, ← darts G, rows,
      mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [rows, card_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : G.Adj u v
  · simpa [h, add_comm] using free_vertices ht h
  · simp [h]

/-- Recover a graph from the parent and the marked edge that was deleted. -/
theorem recover {n : ℕ} {G H : SimpleGraph (Fin n)} {u x : Fin n}
    (hg : G.Adj u x) (hh : H.Adj u x)
    (he : G.deleteEdges (↑({s(u,x)} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) =
      H.deleteEdges (↑({s(u,x)} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))) : G = H := by
  have h := congrArg (fun J : SimpleGraph (Fin n) => J.edgeFinset) he
  simp only [edgeFinset_deleteEdges, sdiff_singleton_eq_erase] at h
  have g : s(u,x) ∈ G.edgeFinset := mem_edgeFinset.mpr hg
  have k : s(u,x) ∈ H.edgeFinset := mem_edgeFinset.mpr hh
  apply edgeFinset_inj.mp
  calc
    _ = insert s(u,x) (G.edgeFinset.erase s(u,x)) := (insert_erase g).symm
    _ = _ := by rw [h, insert_erase k]

/-- Delete ux from a path v-u-x. In the parent, ux has no common
neighbour. Another centre for v,x survives and prevents inserting vx. -/
theorem drop_dart {n m : ℕ} {G : SimpleGraph (Fin n)} (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card = m + 1) {u v x : Fin n}
    (hv : G.Adj u v) (hx : G.Adj u x) (hne : v ≠ x) :
    let H := G.deleteEdges (↑({s(u,x)} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
    (H.CliqueFree 3 ∧ H.edgeFinset.card = m) ∧
    (H.Adj u v ∧ ¬ H.Adj u x ∧ ¬ H.Adj v x) ∧
    (¬ ∃ w, H.Adj w u ∧ H.Adj w x) ∧
    ((∃ w, w ≠ u ∧ G.Adj w v ∧ G.Adj w x) → ∃ w, H.Adj w v ∧ H.Adj w x) := by
  dsimp only
  have hm' : s(u,x) ∈ G.edgeFinset := mem_edgeFinset.mpr hx
  refine ⟨⟨CliqueFree.anti (G.deleteEdges_le _) ht, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [edgeFinset_deleteEdges, sdiff_singleton_eq_erase, card_erase_of_mem hm',
      hm, Nat.add_sub_cancel]
  · apply deleteEdges_adj.mpr
    refine ⟨hv, ?_⟩
    simp [hne, hx.ne]
  · simp [deleteEdges_adj]
  · exact fun a => no_triangle ht hv hx (deleteEdges_adj.mp a).1
  · rintro ⟨w,hwu,hwx⟩
    exact no_triangle ht (deleteEdges_adj.mp hwu).1 (deleteEdges_adj.mp hwx).1 hx
  · rintro ⟨w,hwu,hwv,hwx⟩
    refine ⟨w, deleteEdges_adj.mpr ⟨hwv, ?_⟩, deleteEdges_adj.mpr ⟨hwx, ?_⟩⟩ <;>
      simp [hwu, hwx.ne]

/-- A missing pair with no common neighbour can be inserted. -/
theorem add_clear {n : ℕ} {G : SimpleGraph (Fin n)} (ht : G.CliqueFree 3)
    {u v : Fin n} (h : ¬ ∃ w, G.Adj w u ∧ G.Adj w v) : (G ⊔ edge u v).CliqueFree 3 := by
  have step {a b c : Fin n} (ha : (edge u v).Adj a b) (hb : (G ⊔ edge u v).Adj a c)
      (hc : (G ⊔ edge u v).Adj b c) : False := by
    have ne₁ := hb.ne
    have ne₂ := hc.ne
    obtain ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩ := (edge_adj _ _ _ _).mp ha
    · have x : G.Adj a c := by simpa [sup_adj, edge_adj, ne₁.symm, ne₂.symm] using hb
      have y : G.Adj b c := by simpa [sup_adj, edge_adj, ne₁.symm, ne₂.symm] using hc
      exact h ⟨c,x.symm,y.symm⟩
    · have x : G.Adj a c := by simpa [sup_adj, edge_adj, ne₁.symm, ne₂.symm] using hb
      have y : G.Adj b c := by simpa [sup_adj, edge_adj, ne₁.symm, ne₂.symm] using hc
      exact h ⟨c,y.symm,x.symm⟩
  intro s hs
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hs
  rcases (sup_adj _ _ _ _).mp hab with ab|ab
  · rcases (sup_adj _ _ _ _).mp hac with ac|ac
    · rcases (sup_adj _ _ _ _).mp hbc with bc|bc
      · exact no_triangle ht ab ac bc
      · exact step bc hab.symm hac.symm
    · exact step ac hab hbc.symm
  · exact step ab hac hbc

/-- An ordered pair is diagonal, an edge, addable, or blocked. -/
theorem pairs {n : ℕ} (G : SimpleGraph (Fin n)) :
    (univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ ∃ u, G.Adj u p.1 ∧ G.Adj u p.2)).card +
    (univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ∃ u, G.Adj u p.1 ∧ G.Adj u p.2)).card +
    2 * G.edgeFinset.card + n = n^2 := by
  let d : Fin n × Fin n → Prop := fun p => p.1 ≠ p.2
  let e : Fin n × Fin n → Prop := fun p => G.Adj p.1 p.2
  let a : Fin n × Fin n → Prop := fun p => ¬ ∃ u, G.Adj u p.1 ∧ G.Adj u p.2
  let t := univ.filter d
  let s := t.filter fun p => ¬ e p
  have ht : t.card + n = n^2 := by
    have h := card_filter_add_card_filter_not (s := univ) d
    have he : (univ.filter fun p => ¬ d p).card = n := by
      rw [rows]
      have hrow (x : Fin n) : (univ.filter fun y => ¬ d (x,y)) = {x} := by
        ext y
        simp [d, eq_comm]
      simp only [hrow, card_singleton, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
    rw [he, card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_two] at h
    exact h
  have hs : s.card + 2 * G.edgeFinset.card + n = n^2 := by
    have h := card_filter_add_card_filter_not (s := t) e
    have he : t.filter e = univ.filter e := by
      ext p
      simp only [t, d, e, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      exact fun h => h.ne
    rw [he] at h
    have hd : (univ.filter e).card = 2 * G.edgeFinset.card := darts G
    rw [hd, add_comm] at h
    exact (congrArg (· + n) h).trans ht
  have h := card_filter_add_card_filter_not (s := s) a
  rw [← h] at hs
  simpa only [s, t, a, d, e, filter_filter, not_not, and_assoc] using hs

/-- Each blocked ordered pair is witnessed by a path, and paths with a
unique centre inject back into the blocked ordered pairs. -/
theorem multiplicity {n : ℕ} (G : SimpleGraph (Fin n)) (ht : G.CliqueFree 3) :
    let D := (univ.filter (fun z : Fin n × Fin n × Fin n => G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ z.2.1 ≠ z.2.2)).card
    let M := (univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ∃ u, G.Adj u p.1 ∧ G.Adj u p.2)).card
    let B := (univ.filter (fun z : Fin n × Fin n × Fin n =>
      (G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ z.2.1 ≠ z.2.2) ∧
      ∃ w, w ≠ z.1 ∧ G.Adj w z.2.1 ∧ G.Adj w z.2.2)).card
    M ≤ D ∧ D ≤ M + B := by
  let P := univ.filter (fun z : Fin n × Fin n × Fin n => G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ z.2.1 ≠ z.2.2)
  let M := univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ∃ u, G.Adj u p.1 ∧ G.Adj u p.2)
  let r := fun z : Fin n × Fin n × Fin n => ∃ w, w ≠ z.1 ∧ G.Adj w z.2.1 ∧ G.Adj w z.2.2
  let proj := fun z : Fin n × Fin n × Fin n => z.2
  have hs : M ⊆ P.image proj := by
    intro p hp
    obtain ⟨_, hne, _, u, huv, hux⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨(u,p), mem_filter.mpr ⟨mem_univ _, huv,hux,hne⟩,rfl⟩
  have hu : (P.filter fun z => ¬ r z).card ≤ M.card := by
    apply card_le_card_of_injOn proj
    · intro z hz
      obtain ⟨hz',_⟩ := mem_filter.mp hz
      obtain ⟨_,hv,hx,hne⟩ := mem_filter.mp hz'
      exact mem_filter.mpr ⟨mem_univ _, hne, no_triangle ht hv hx, z.1, hv,hx⟩
    · intro z hz w hw he
      obtain ⟨_,huniq⟩ := mem_filter.mp hz
      obtain ⟨hw',_⟩ := mem_filter.mp hw
      obtain ⟨_,hv,hx,_⟩ := mem_filter.mp hw'
      change z.2 = w.2 at he
      apply Prod.ext _ he
      by_contra h
      apply huniq
      exact ⟨w.1,Ne.symm h,he.symm ▸ hv,he.symm ▸ hx⟩
  have h := card_filter_add_card_filter_not (s := P) r
  refine ⟨(card_le_card hs).trans card_image_le, ?_⟩
  have hb : P.card ≤ M.card + (P.filter r).card := by omega
  simpa only [P,M,r,filter_filter] using hb

/-- Count a marked object by first choosing its underlying object. -/
theorem marked {α β : Type*} [Fintype β] (s : Finset α) (p : α → β → Prop)
    [(x : α) → DecidablePred (p x)] :
    ((s ×ˢ univ).filter fun z => p z.1 z.2).card =
      ∑ x ∈ s, (univ.filter (p x)).card := by
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro x _
  rw [card_filter]

/-- Bijection between legal ordered additions and marked oriented edges
at the next rank. -/
theorem additions (n m : ℕ) :
    (∑ G ∈ univ.filter (fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = m),
      (univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ ∃ u, G.Adj u p.1 ∧ G.Adj u p.2)).card) =
    2 * (m+1) * f n (m+1) := by
  let L := fun m => univ.filter (fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = m)
  let A := fun G : SimpleGraph (Fin n) => fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ ∃ u, G.Adj u p.1 ∧ G.Adj u p.2
  let D := fun G : SimpleGraph (Fin n) => fun p : Fin n × Fin n => G.Adj p.1 p.2
  have ec : (∑ H ∈ L (m+1), (univ.filter (D H)).card) = 2 * (m+1) * f n (m+1) := by
    calc
      _ = ∑ _H ∈ L (m+1), 2 * (m+1) := by
        apply sum_congr rfl
        intro H hH
        have h : H.edgeFinset.card = m+1 := (mem_filter.mp hH).2.2
        exact (darts H).trans (congrArg (2 * ·) h)
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
  refine Eq.trans (marked (L m) A).symm (Eq.trans ?_ ((marked (L (m+1)) D).trans ec))
  apply card_nbij' (fun p => (p.1 ⊔ edge p.2.1 p.2.2, p.2))
    (fun p => (p.1.deleteEdges (↑({s(p.2.1,p.2.2)} : Finset (Sym2 (Fin n))) : Set _), p.2))
  · rintro ⟨G,u,x⟩ h
    obtain ⟨hG,hne,hn,hc⟩ := mem_filter.mp h
    obtain ⟨_,ht,hm⟩ := mem_filter.mp (mem_product.mp hG).1
    change u ≠ x at hne
    change ¬ G.Adj u x at hn
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,add_clear ht hc, ?_⟩,
      mem_univ _⟩, ?_⟩
    · let fc := fun J : SimpleGraph (Fin n) => (inferInstance : Fintype J.edgeSet)
      exact (@SimpleGraph.card_edgeFinset_sup_edge (Fin n) G u x _ _ (fc (G ⊔ edge u x))
        hn hne).trans (congrArg (·+1) hm)
    · exact (sup_adj _ _ _ _).mpr (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩))
  · rintro ⟨G,u,x⟩ h
    obtain ⟨hG,hux⟩ := mem_filter.mp h
    obtain ⟨_,ht,hm⟩ := mem_filter.mp (mem_product.mp hG).1
    change G.Adj u x at hux
    have hm' : s(u,x) ∈ G.edgeFinset := mem_edgeFinset.mpr hux
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      CliqueFree.anti (G.deleteEdges_le _) ht, ?_⟩,mem_univ _⟩,hux.ne,?_,?_⟩
    · simp only [edgeFinset_deleteEdges, sdiff_singleton_eq_erase, card_erase_of_mem hm',
        hm, Nat.add_sub_cancel]
    · simp [deleteEdges_adj]
    · rintro ⟨w,hwu,hwx⟩
      exact no_triangle ht (deleteEdges_adj.mp hwu).1 (deleteEdges_adj.mp hwx).1 hux
  · rintro ⟨G,u,x⟩ h
    obtain ⟨_,hne,hn,_⟩ := mem_filter.mp h
    change u ≠ x at hne
    change ¬ G.Adj u x at hn
    have hh : s(u,x) ∉ G.edgeFinset := fun h => hn (mem_edgeFinset.mp h)
    refine Prod.ext (edgeFinset_inj.mp ?_) rfl
    simp only [edgeFinset_deleteEdges, sdiff_singleton_eq_erase, G.edgeFinset_sup_edge hn hne,
      cons_eq_insert, erase_insert hh]
  · rintro ⟨G,u,x⟩ h
    obtain ⟨_,hux⟩ := mem_filter.mp h
    change G.Adj u x at hux
    have hm : s(u,x) ∈ G.edgeFinset := mem_edgeFinset.mpr hux
    let H := G.deleteEdges (↑({s(u,x)} : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))
    have hn : ¬ H.Adj u x := by simp [H,deleteEdges_adj]
    refine Prod.ext (edgeFinset_inj.mp ?_) rfl
    change (H ⊔ edge u x).edgeFinset = G.edgeFinset
    rw [H.edgeFinset_sup_edge hn hux.ne,cons_eq_insert]
    simp only [H,edgeFinset_deleteEdges,sdiff_singleton_eq_erase,insert_erase hm]

/-- The switching inequality. Charge every ordered path to an ordered edge
and an isolated vertex in the preceding layer. Charge a second, reversed
copy only when the endpoints have another common neighbour. -/
theorem switch (n m : ℕ) :
    (∑ G ∈ univ.filter (fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = m+1),
      (univ.filter (fun z : Fin n × Fin n × Fin n => G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ z.2.1 ≠ z.2.2)).card) +
    (∑ G ∈ univ.filter (fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = m+1),
      (univ.filter (fun z : Fin n × Fin n × Fin n =>
      (G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ z.2.1 ≠ z.2.2) ∧
      ∃ w, w ≠ z.1 ∧ G.Adj w z.2.1 ∧ G.Adj w z.2.2)).card) ≤
    (∑ G ∈ univ.filter (fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = m),
      (univ.filter (fun z : Fin n × Fin n × Fin n => G.Adj z.1 z.2.1 ∧ ¬ G.Adj z.1 z.2.2 ∧ ¬ G.Adj z.2.1 z.2.2)).card) := by
  let L := fun m => univ.filter (fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = m)
  let P := fun G : SimpleGraph (Fin n) => fun z : Fin n × Fin n × Fin n => G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ z.2.1 ≠ z.2.2
  let B := fun G : SimpleGraph (Fin n) => fun z : Fin n × Fin n × Fin n =>
      (G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ z.2.1 ≠ z.2.2) ∧
      ∃ w, w ≠ z.1 ∧ G.Adj w z.2.1 ∧ G.Adj w z.2.2
  let S := fun G : SimpleGraph (Fin n) => fun z : Fin n × Fin n × Fin n => G.Adj z.1 z.2.1 ∧ ¬ G.Adj z.1 z.2.2 ∧ ¬ G.Adj z.2.1 z.2.2
  let fc := fun J : SimpleGraph (Fin n) => (inferInstance : Fintype J.edgeSet)
  have put (J : SimpleGraph (Fin n)) {i : Fintype J.edgeSet}
      (h : J.CliqueFree 3 ∧ (@SimpleGraph.edgeFinset _ J i).card = m) : J ∈ L m := by
    have hi : i = fc J := Subsingleton.elim _ _
    subst i
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  let T := ((L m) ×ˢ univ).filter fun z => S z.1 z.2
  let K := fun z : SimpleGraph (Fin n) × Fin n × Fin n × Fin n =>
    ∃ w, z.1.Adj w z.2.1 ∧ z.1.Adj w z.2.2.2
  have hc : (((L (m+1)) ×ˢ univ).filter fun z => P z.1 z.2).card ≤
      (T.filter fun z => ¬ K z).card := by
    apply card_le_card_of_injOn (fun z =>
      (z.1.deleteEdges (↑({s(z.2.1,z.2.2.2)} : Finset (Sym2 (Fin n))) : Set _), z.2))
    · rintro ⟨G,u,v,x⟩ h
      obtain ⟨hG,hv,hx,hne⟩ := mem_filter.mp h
      obtain ⟨_,ht,hm⟩ := mem_filter.mp (mem_product.mp hG).1
      obtain ⟨hl,hs,hk,_⟩ := drop_dart ht hm hv hx hne
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨put _ hl,mem_univ _⟩,hs⟩,hk⟩
    · rintro ⟨G,u,v,x⟩ hG ⟨H,a,b,y⟩ hH he
      simp only [Prod.mk.injEq] at he
      obtain ⟨he,rfl,rfl,rfl⟩ := he
      exact Prod.ext (recover (mem_filter.mp hG).2.2.1 (mem_filter.mp hH).2.2.1 he) rfl
  have hd : (((L (m+1)) ×ˢ univ).filter fun z => B z.1 z.2).card ≤
      (T.filter K).card := by
    apply card_le_card_of_injOn (fun z =>
      (z.1.deleteEdges (↑({s(z.2.1,z.2.2.2)} : Finset (Sym2 (Fin n))) : Set _),
        z.2.2.1,z.2.1,z.2.2.2))
    · rintro ⟨G,u,v,x⟩ h
      obtain ⟨hG,⟨hv,hx,hne⟩,hb⟩ := mem_filter.mp h
      obtain ⟨_,ht,hm⟩ := mem_filter.mp (mem_product.mp hG).1
      obtain ⟨hl,⟨ha,hb',hc'⟩,_,hk⟩ := drop_dart ht hm hv hx hne
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨put _ hl,mem_univ _⟩,ha.symm,hc',hb'⟩,hk hb⟩
    · rintro ⟨G,u,v,x⟩ hG ⟨H,a,b,y⟩ hH he
      simp only [Prod.mk.injEq] at he
      obtain ⟨he,rfl,rfl,rfl⟩ := he
      exact Prod.ext (recover (mem_filter.mp hG).2.1.2.1 (mem_filter.mp hH).2.1.2.1 he) rfl
  have hh := (Nat.add_le_add hd hc).trans (card_filter_add_card_filter_not (s := T) K).le
  rw [add_comm] at hh
  exact le_trans (congrArg₂ (· + ·) (marked (L (m+1)) P).symm
    (marked (L (m+1)) B).symm).le (le_trans hh (marked (L m) S).le)

/-- Statistics within one layer. P counts ordered paths, B the ones with
a second centre, and S triples spanning just their first edge. -/
theorem layer (n m : ℕ) :
    let P := (∑ G ∈ univ.filter (fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = m),
      (univ.filter (fun z : Fin n × Fin n × Fin n => G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ z.2.1 ≠ z.2.2)).card)
    let B := (∑ G ∈ univ.filter (fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = m),
      (univ.filter (fun z : Fin n × Fin n × Fin n =>
      (G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ z.2.1 ≠ z.2.2) ∧
      ∃ w, w ≠ z.1 ∧ G.Adj w z.2.1 ∧ G.Adj w z.2.2)).card)
    let S := (∑ G ∈ univ.filter (fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = m),
      (univ.filter (fun z : Fin n × Fin n × Fin n => G.Adj z.1 z.2.1 ∧ ¬ G.Adj z.1 z.2.2 ∧ ¬ G.Adj z.2.1 z.2.2)).card)
    S + 2 * P + 4 * m * f n m = 2 * n * m * f n m ∧
    4 * m^2 * f n m ≤ n * (P + 2 * m * f n m) ∧
    n^2 * f n m ≤ 2 * (m+1) * f n (m+1) + (2*m+n) * f n m + P ∧
    P + 2 * (m+1) * f n (m+1) + (2*m+n) * f n m ≤ B + n^2 * f n m := by
  let L := univ.filter (fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = m)
  let P := fun G : SimpleGraph (Fin n) =>
    (univ.filter (fun z : Fin n × Fin n × Fin n => G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ z.2.1 ≠ z.2.2)).card
  let B := fun G : SimpleGraph (Fin n) =>
    (univ.filter (fun z : Fin n × Fin n × Fin n =>
      (G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ z.2.1 ≠ z.2.2) ∧
      ∃ w, w ≠ z.1 ∧ G.Adj w z.2.1 ∧ G.Adj w z.2.2)).card
  let S := fun G : SimpleGraph (Fin n) =>
    (univ.filter (fun z : Fin n × Fin n × Fin n => G.Adj z.1 z.2.1 ∧ ¬ G.Adj z.1 z.2.2 ∧ ¬ G.Adj z.2.1 z.2.2)).card
  let A := fun G : SimpleGraph (Fin n) =>
    (univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ ∃ u, G.Adj u p.1 ∧ G.Adj u p.2)).card
  have hc (a : ℕ) : (∑ _G ∈ L, a) = a * f n m := by
    rw [sum_const, smul_eq_mul, mul_comm]
    rfl
  have ha : (∑ G ∈ L, A G) = 2 * (m+1) * f n (m+1) := additions n m
  have h1 : (∑ G ∈ L, (S G + 2 * P G + 4*m)) = ∑ _G ∈ L, 2*n*m := by
    apply sum_congr rfl
    intro G hG
    obtain ⟨_,ht,hm⟩ := mem_filter.mp hG
    have hs := singles G ht
    rw [← wedges, hm] at hs
    change S G + 2 * (P G + 2 * m) = n * (2 * m) at hs
    linarith only [hs]
  have h2 : (∑ _G ∈ L, 4*m^2) ≤ ∑ G ∈ L, n * (P G + 2 * m) := by
    apply sum_le_sum
    intro G hG
    have hm : G.edgeFinset.card = m := (mem_filter.mp hG).2.2
    have h := four_mul_sq_edges_le G
    rw [Fintype.card_fin, ← wedges, hm] at h
    exact h
  have h3 (G) (hG : G ∈ L) :
      n^2 ≤ A G + (2*m+n) + P G ∧ P G + A G + (2*m+n) ≤ B G + n^2 := by
    obtain ⟨_,ht,hm⟩ := mem_filter.mp hG
    let M := (univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ∃ u, G.Adj u p.1 ∧ G.Adj u p.2)).card
    have hp := pairs G
    rw [hm] at hp
    change A G + M + 2*m + n = n^2 at hp
    have h : M ≤ P G ∧ P G ≤ M + B G := multiplicity G ht
    omega
  have h4 := sum_le_sum (s := L) (fun G hG => (h3 G hG).1)
  have h5 := sum_le_sum (s := L) (fun G hG => (h3 G hG).2)
  simp only [sum_add_distrib, ← mul_sum, ha, hc] at h1 h2 h4 h5
  exact ⟨h1,h2,h4,h5⟩

/-- Both directions of the transfer. The last inequality retains the
contribution from the layer two steps above the starting one. -/
theorem transfer (n m : ℕ) :
    8*m^2 * f n m ≤ 2*n^2*m * f n m ∧
    n^2 * f n (m+1) + 4*m * f n m ≤
      2*(m+2)*f n (m+2) + (2*(m+1)+n)*f n (m+1) + 2*n*m*f n m ∧
    (8*(m+1)^2 + n^2) * f n (m+1) + 2*n*(m+2)*f n (m+2) + 8*m^2*f n m ≤
      2*n^2*m*f n m + (2*n*(m+1)+n^3)*f n (m+1) := by
  have aux (v w x P Q B S : ℕ)
      (h1 : S + 2*P + 4*m*v = 2*n*m*v)
      (h2 : 4*m^2*v ≤ n*(P + 2*m*v))
      (h3 : 4*(m+1)^2*w ≤ n*(Q + 2*(m+1)*w))
      (h4 : n^2*w ≤ 2*(m+2)*x + (2*(m+1)+n)*w + Q)
      (h5 : Q + 2*(m+2)*x + (2*(m+1)+n)*w ≤ B + n^2*w)
      (hs : Q + B ≤ S) :
      8*m^2*v ≤ 2*n^2*m*v ∧
      n^2*w + 4*m*v ≤ 2*(m+2)*x + (2*(m+1)+n)*w + 2*n*m*v ∧
      (8*(m+1)^2+n^2)*w + 2*n*(m+2)*x + 8*m^2*v ≤
        2*n^2*m*v + (2*n*(m+1)+n^3)*w := by
    have hp : n*S + 8*m^2*v ≤ 2*n^2*m*v := by
      linarith only [congrArg (n * ·) h1,h2]
    refine ⟨le_trans (Nat.le_add_left _ _) hp, ?_, ?_⟩
    · linarith only [h4,hs,h1,Nat.zero_le B,Nat.zero_le P]
    · linarith only [hp,h3,Nat.mul_le_mul_left n h5,Nat.mul_le_mul_left n hs]
  obtain ⟨h1,h2,_,_⟩ := layer n m
  obtain ⟨_,h3,h4,h5⟩ := layer n (m+1)
  exact aux _ _ _ _ _ _ _ h1 h2 h3 h4 h5 (switch n m)

/-- The increasing-prefix recurrence starts with equality at the empty graph. -/
theorem first (n : ℕ) : n^2 * f n 0 = 2 * f n 1 + n * f n 0 := by
  have aux (v w P S B : ℕ) (h1 : S + 2 * P + 4*0*v = 2*n*0*v)
      (h3 : n^2*v ≤ 2*(0+1)*w + (2*0+n)*v + P)
      (h4 : P + 2*(0+1)*w + (2*0+n)*v ≤ B + n^2*v) (hB : B ≤ P) :
      n^2*v = 2*w+n*v := by
    linarith only [h1,h3,h4,hB,Nat.zero_le S,Nat.zero_le P]
  obtain ⟨h1,_,h3,h4⟩ := layer n 0
  refine aux _ _ _ _ _ h1 h3 h4 ?_
  apply sum_le_sum
  intro G _
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.1⟩

/-- Support follows from the same inequalities, even at empty upper ranks. -/
theorem support {n m : ℕ} (h : 0 < f n m) : 4*m ≤ n^2 := by
  by_cases hz : m = 0
  · simp [hz]
  have hp := Nat.mul_pos (Nat.mul_pos (show 0 < 2 by decide) (Nat.pos_of_ne_zero hz)) h
  apply Nat.le_of_mul_le_mul_right _ hp
  linarith only [(transfer n m).1]

/-- Polynomial upper-tail test, free of division and rounding. -/
theorem dense {n m : ℕ}
    (h : 2*n^2*m + 2*n*(m+1) + n^3 < 8*m^2 + 8*(m+1)^2 + n^2) :
    f n (m+1) ≤ f n m := by
  by_contra! hf
  have hp : 0 < f n (m+1) := Nat.zero_lt_of_lt hf
  have hcap : 4*m ≤ n^2 := by have := support hp; omega
  have hcoef : 8*m^2 ≤ 2*n^2*m := by
    linarith only [Nat.mul_le_mul_right (2*m) hcap]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hf.le
  have hr' : 8*m^2*f n (m+1) + 2*n^2*m*f n m ≤
      2*n^2*m*f n (m+1) + 8*m^2*f n m := by
    rw [hr]
    linarith only [Nat.mul_le_mul_right r hcoef]
  linarith only [(transfer n m).2.2, Nat.mul_lt_mul_of_pos_right h hp,hr',
    Nat.zero_le (2*n*(m+2)*f n (m+2))]

/-- A convenient uniform upper cutoff, asymptotic to one eighth of n squared. -/
theorem dense_line {n m : ℕ} (h : n^2 + 5*n ≤ 8*m) : f n (m+1) ≤ f n m := by
  apply dense
  have hn : n ≤ n^2 := by
    cases n with
    | zero => decide
    | succ k => nlinarith
  linarith only [Nat.mul_le_mul_left (2*m) h,Nat.mul_le_mul_left n h,hn,
    Nat.zero_le n,Nat.zero_le m]

/-- Carry a common lower bound on twice the mean number of legal
ordered extensions throughout a prefix. No division by a rank size. -/
theorem prefix_bound {n k : ℕ} (hk : 0 < k) (m : ℕ)
    (hl : k+n+2*m ≤ n^2) (hq : 16 * (n-2) * m * (m-1) ≤ k^2) :
    k * f n m ≤ 4 * (m+1) * f n (m+1) := by
  induction m with
  | zero =>
    have h : k+n ≤ n^2 := by omega
    linarith only [Nat.mul_le_mul_right (f n 0) h, first n,Nat.zero_le (f n 1)]
  | succ i ih =>
    rw [Nat.succ_sub_one] at hq
    have hp : 16 * (n-2) * i * (i-1) ≤ k^2 :=
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ i)) (Nat.sub_le i 1)) hq
    have hind := ih (by omega) hp
    have hrec : k * f n (i+1) ≤ 2 * (i+2) * f n (i+2) + 2 * (n-2) * i * f n i := by
      have hn : n ≤ n-2+2 := by omega
      linarith only [(transfer n i).2.1, Nat.mul_le_mul_right (f n (i+1)) hl,
        Nat.mul_le_mul_right (2*i*f n i) hn]
    apply Nat.le_of_mul_le_mul_left _ hk
    linarith only [Nat.mul_le_mul_left (2*k) hrec,
      Nat.mul_le_mul_left (4*(n-2)*i) hind, Nat.mul_le_mul_right (f n (i+1)) hq]

/-- Increasing prefix, of order n to the three halves. -/
theorem sparse {n m : ℕ} (hl : 6*m+n+4 ≤ n^2)
    (hq : 16 * (n-2) * m * (m-1) ≤ (n^2 - n - 2*m)^2) :
    f n m ≤ f n (m+1) := by
  let k := n^2 - n - 2*m
  have h : 4*(m+1) ≤ k := by dsimp [k]; omega
  have hb := prefix_bound (k := k) (by omega) m (by dsimp [k]; omega) hq
  exact Nat.le_of_mul_le_mul_left (le_trans (Nat.mul_le_mul_right _ h) hb) (by omega)

/-- An inhomogeneous extension estimate recovers the linear prefix even
when the uniform square test is wasteful at small orders. -/
theorem linear_rate {n m : ℕ} (h : m+2 ≤ n) :
    n^2 * f n m ≤ (n+m*(m+1)) * f n m + 2*(m+1) * f n (m+1) := by
  induction m with
  | zero => simpa only [zero_mul, add_zero, zero_add, mul_one, add_comm] using (first n).le
  | succ i ih =>
    have hc : n + i*(i+1) + 4*n ≤ n^2 + 8 := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
      rw [ha]
      nlinarith
    have hb : 2*n*f n i ≤ 4*f n i + (i+1)*f n (i+1) := by
      linarith only [Nat.mul_le_mul_right (f n i) hc, ih (by omega)]
    linarith only [(transfer n i).2.1,Nat.mul_le_mul_left i hb]

theorem linear_prefix {n m : ℕ} (h : m+2 ≤ n) : f n m ≤ f n (m+1) := by
  have hc : n + m*(m+1) + 2*(m+1) ≤ n^2 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
    rw [ha]
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(m+1) by omega)
  linarith only [linear_rate h,Nat.mul_le_mul_right (f n m) hc]

/-- A strict fall starts a constant stretch. If no such stretch can
end in an increase, the first fall gives a mode. -/
theorem mode_of_no_valley {a : ℕ → ℕ}
    (tail : ∃ r, ∀ j, r ≤ j → a (j+1) ≤ a j)
    (step : ∀ i j, i < j → a (i+1) < a i →
      (∀ k, i < k → k ≤ j → a k = a j) → a (j+1) ≤ a j) :
    ∃ m : ℕ, ∀ e : ℕ, (e < m → a e ≤ a (e+1)) ∧ (m ≤ e → a (e+1) ≤ a e) := by
  by_cases h : ∃ i, a (i+1) < a i
  · let m := Nat.find h
    have hd : a (m+1) < a m := Nat.find_spec h
    have runs (j : ℕ) (hj : m+1 ≤ j) :
        ∃ i, i < j ∧ a (i+1) < a i ∧ ∀ k, i < k → k ≤ j → a k = a j := by
      induction j, hj using Nat.le_induction with
      | base =>
        refine ⟨m,by omega,hd,?_⟩
        intro k hk hl
        rw [show k = m+1 by omega]
      | succ j _ ih =>
        obtain ⟨i,hi,hf,hc⟩ := ih
        rcases (step i j hi hf hc).eq_or_lt with he|he
        · refine ⟨i, by omega, hf, ?_⟩
          intro k hk hl
          by_cases hkj : k = j+1
          · rw [hkj]
          · exact (hc k hk (by omega)).trans he.symm
        · refine ⟨j,by omega,he,?_⟩
          intro k hk hl
          rw [show k = j+1 by omega]
    refine ⟨m, fun j => ⟨fun hj => le_of_not_gt (Nat.find_min h hj), ?_⟩⟩
    intro hj
    rcases hj.eq_or_lt with hje|hjt
    · rw [← hje]
      exact hd.le
    · obtain ⟨i,hi,hf,hc⟩ := runs j hjt
      exact step i j hi hf hc
  · obtain ⟨m,hm⟩ := tail
    exact ⟨m,fun j => ⟨fun _ => le_of_not_gt (fun h' => h ⟨j,h'⟩),hm j⟩⟩

end TriangleLayer

namespace TriangleLayer
open Finset SimpleGraph
open OMA.S_mo_435881

-- The next four results are due to jh005479-sudo in the first reduction.
-- We use the edge budget at the few small orders where it gives a better
-- cutoff. The switching inequality and both new tail tests are independent.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c8631bb2ee67dd88fda8d492e703a863c008633/reductions/mo-435881.R1.lean#L32-L44 (via LTS Wiki)
theorem reverse_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → Fin n → ℚ) :
    ∑ v, ∑ u ∈ G.neighborFinset v, w v u = ∑ v, ∑ u ∈ G.neighborFinset v, w u v := by
  classical
  simp only [neighborFinset_eq_filter, sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · simp [h, show ¬ G.Adj v u from fun hv => h hv.symm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c8631bb2ee67dd88fda8d492e703a863c008633/reductions/mo-435881.R1.lean#L47-L64 (via LTS Wiki)
theorem neighbor_average {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v, (G.degree v : ℚ)) ≤ ∑ v, ∑ u ∈ G.neighborFinset v, (G.degree u : ℚ) / G.degree v := by
  classical
  have edgeAM {v u : Fin n} (h : G.Adj v u) :
      (2 : ℚ) ≤ (G.degree u : ℚ) / G.degree v + (G.degree v : ℚ) / G.degree u := by
    have hu : (0 : ℚ) < G.degree u := by exact_mod_cast h.degree_pos_right
    have hv : (0 : ℚ) < G.degree v := by exact_mod_cast h.degree_pos_left
    field_simp
    nlinarith [sq_nonneg ((G.degree u : ℚ) - G.degree v)]
  have hsum : (∑ v, ∑ _u ∈ G.neighborFinset v, (2 : ℚ)) ≤
      ∑ v, ∑ u ∈ G.neighborFinset v,
        ((G.degree u : ℚ) / G.degree v + (G.degree v : ℚ) / G.degree u) := by
    exact sum_le_sum fun v _ => sum_le_sum fun u hu => edgeAM ((G.mem_neighborFinset _ _).1 hu)
  have hre := reverse_sum G (fun v u => (G.degree u : ℚ) / G.degree v)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
    ← sum_mul] at hsum
  rw [← hre] at hsum
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c8631bb2ee67dd88fda8d492e703a863c008633/reductions/mo-435881.R1.lean#L68-L88 (via LTS Wiki)
theorem neighborhood_budget {n : ℕ} {G A : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel A.Adj]
    (ht : G.CliqueFree 3) (hdis : ∀ {v w}, A.Adj v w → ¬ G.Adj v w)
    (hfree : ∀ {v w z}, A.Adj v w → G.Adj v z → ¬ G.Adj w z)
    {v u : Fin n} (h : G.Adj v u) : G.degree u + G.degree v + A.degree v ≤ n := by
  classical
  have hd : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    apply Finset.disjoint_left.2
    intro w huw hvw
    have hcl := G.isIndepSet_neighborSet_of_triangleFree ht v
    exact hcl h ((G.mem_neighborFinset _ _).1 hvw) ((G.mem_neighborFinset _ _).1 huw).ne ((G.mem_neighborFinset _ _).1 huw)
  have had : Disjoint (G.neighborFinset u ∪ G.neighborFinset v) (A.neighborFinset v) := by
    apply Finset.disjoint_left.2
    intro w hw haw
    have hA := (A.mem_neighborFinset _ _).1 haw
    rcases mem_union.1 hw with huw | hvw
    · exact hfree hA h ((G.mem_neighborFinset _ _).1 huw).symm
    · exact hdis hA ((G.mem_neighborFinset _ _).1 hvw)
  have cap := card_le_univ (G.neighborFinset u ∪ G.neighborFinset v ∪ A.neighborFinset v)
  simpa only [card_union_of_disjoint had, card_union_of_disjoint hd, card_neighborFinset_eq_degree,
    Fintype.card_fin] using cap

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c8631bb2ee67dd88fda8d492e703a863c008633/reductions/mo-435881.R1.lean#L92-L123 (via LTS Wiki)
theorem edge_budget {n : ℕ} (G A : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel A.Adj]
    (ht : G.CliqueFree 3) (hdis : ∀ {v w}, A.Adj v w → ¬ G.Adj v w)
    (hfree : ∀ {v w z}, A.Adj v w → G.Adj v z → ¬ G.Adj w z) :
    4 * G.edgeFinset.card + 2 * A.edgeFinset.card ≤ n ^ 2 := by
  classical
  have row (v : Fin n) :
      (∑ u ∈ G.neighborFinset v, (G.degree u : ℚ) / G.degree v) + G.degree v + A.degree v ≤ n := by
    by_cases hzero : G.degree v = 0
    · have hem : G.neighborFinset v = ∅ := card_eq_zero.1 (by simpa using hzero)
      have cap := card_le_univ (A.neighborFinset v)
      simpa [hem, hzero] using (show (A.degree v : ℚ) ≤ n by exact_mod_cast (by simpa using cap : A.degree v ≤ n))
    have hpos : (0 : ℚ) < G.degree v := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hm : (∑ u ∈ G.neighborFinset v, (G.degree u : ℚ) / G.degree v) ≤
        ∑ _u ∈ G.neighborFinset v, ((n : ℚ) - G.degree v - A.degree v) / G.degree v := by
      apply sum_le_sum
      intro u hu
      apply div_le_div_of_nonneg_right _ hpos.le
      have hi := neighborhood_budget ht hdis hfree ((G.mem_neighborFinset _ _).1 hu)
      have hreal : (G.degree u : ℚ) + G.degree v + A.degree v ≤ n := by exact_mod_cast hi
      linarith
    simp only [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul] at hm
    have he : (G.degree v : ℚ) * (((n : ℚ) - G.degree v - A.degree v) / G.degree v) =
        (n : ℚ) - G.degree v - A.degree v := by field_simp
    rw [he] at hm
    linarith
  have hs := sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => row v)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have ha := neighbor_average G
  have hg' : (∑ v, (G.degree v : ℚ)) = 2 * G.edgeFinset.card := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have ha' : (∑ v, (A.degree v : ℚ)) = 2 * A.edgeFinset.card := by exact_mod_cast A.sum_degrees_eq_twice_card_edges
  have hfinal : (4 : ℚ) * G.edgeFinset.card + 2 * A.edgeFinset.card ≤ (n : ℚ) ^ 2 := by linarith
  exact_mod_cast hfinal

open Classical

/-- In the oriented addition count the old budget supplies a second
upper estimate, useful even where the square test is inconclusive. -/
theorem edge_tail {n m : ℕ} (hm : n^2 ≤ 6*m+2) : f n (m+1) ≤ f n m := by
  let L := univ.filter (fun G : SimpleGraph (Fin n) => G.CliqueFree 3 ∧ G.edgeFinset.card = m)
  let U := fun G : SimpleGraph (Fin n) => (univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ ∃ u, G.Adj u p.1 ∧ G.Adj u p.2)).card
  have hu (G : SimpleGraph (Fin n)) (hg : G ∈ L) : 4*m + U G ≤ n^2 := by
    obtain ⟨_,ht,he⟩ := mem_filter.mp hg
    -- Admissible graph and disjointness argument from addition_budget.
    -- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c8631bb2ee67dd88fda8d492e703a863c008633/reductions/mo-435881.R1.lean#L176-L203 (via LTS Wiki)
    let A : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun v w =>
      ¬ G.Adj v w ∧ ∀ z, G.Adj v z → ¬ G.Adj w z)
    have hdis {v w : Fin n} (ha : A.Adj v w) : ¬ G.Adj v w := by
      rcases ha.2 with h | h
      · exact h.1
      · exact fun hadj => h.1 hadj.symm
    have hfree {v w z : Fin n} (ha : A.Adj v w) (hvz : G.Adj v z) : ¬ G.Adj w z := by
      rcases ha.2 with h | h
      · exact h.2 z hvz
      · exact fun hwz => h.2 z hwz hvz
    let dc := fun J : SimpleGraph (Fin n) => (inferInstance : DecidableRel J.Adj)
    have hcap := @edge_budget n G A (dc G) (dc A) ht hdis hfree
    rw [he, ← darts A] at hcap
    refine le_trans (Nat.add_le_add (le_refl _) (card_le_card ?_)) hcap
    intro p hp
    obtain ⟨_,hne,hn,hc⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_univ _,hne,Or.inl ⟨hn,fun z hv hw => hc ⟨z,hv.symm,hw.symm⟩⟩⟩
  have h := sum_le_sum (s := L) hu
  have ha : (∑ G ∈ L, U G) = 2*(m+1) * f n (m+1) := additions n m
  rw [sum_add_distrib,ha,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  have hc : L.card = f n m := rfl
  rw [hc] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(m+1) by omega)
  linarith only [h,Nat.mul_le_mul_right (f n m) hm]

end TriangleLayer

namespace OMA.R_mo_435881_R2
open OMA.S_mo_435881
open TriangleLayer

/-- A strict local minimum is impossible inside the remaining interval.
Only three consecutive coefficients occur here. -/
def H1 : Prop := ∀ n i : ℕ, n ≤ i+1 →
    (n^2 < 6*i+n+4 ∨ (n^2-n-2*i)^2 < 16*(n-2)*i*(i-1)) →
    6*(i+1)+2 < n^2 →
    8*(i+1)^2 + 8*(i+2)^2 + n^2 ≤ 2*n^2*(i+1) + 2*n*(i+2) + n^3 →
    f n (i+1) < f n i → f n (i+2) ≤ f n (i+1)

/-- Exclude a flat bottom of length at least two. Every coefficient
between the strict drop and the putative rise must be identical. -/
def H2 : Prop := ∀ n i j : ℕ, i+1 < j → n ≤ i+1 →
    (n^2 < 6*i+n+4 ∨ (n^2-n-2*i)^2 < 16*(n-2)*i*(i-1)) →
    6*j+2 < n^2 →
    8*j^2 + 8*(j+1)^2 + n^2 ≤ 2*n^2*j + 2*n*(j+1) + n^3 →
    f n (i+1) < f n i → (∀ k, i < k → k ≤ j → f n k = f n j) →
    f n (j+1) ≤ f n j

/-- The two residual claims are necessary as well as sufficient. -/
theorem necessary (h : type_of% @OMA.S_mo_435881.main) : H1 ∧ H2 := by
  have noUp (n i j : ℕ) (hi : i < j) (hd : f n (i+1) < f n i) : f n (j+1) ≤ f n j := by
    obtain ⟨m,hm⟩ := h n
    have hmi : m ≤ i := le_of_not_gt (fun h' => ((hm i).1 h').not_gt hd)
    exact (hm j).2 (hmi.trans hi.le)
  exact ⟨fun n i _ _ _ _ => noUp n i (i+1) (Nat.lt_succ_self _),
    fun n i j hi _ _ _ _ hd _ => noUp n i j (by omega) hd⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_435881.main := by
  intro h1 h2 n
  apply mode_of_no_valley
  · exact ⟨n^2,fun j hj => edge_tail (by omega)⟩
  intro i j hij hd hc
  have hi : n ≤ i+1 := by
    by_contra! h
    exact (linear_prefix (n := n) (m := i) (by omega)).not_gt hd
  have hs : n^2 < 6*i+n+4 ∨ (n^2-n-2*i)^2 < 16*(n-2)*i*(i-1) := by
    by_cases h : 6*i+n+4 ≤ n^2
    · exact Or.inr (lt_of_not_ge (fun h' => (sparse h h').not_gt hd))
    · exact Or.inl (lt_of_not_ge h)
  by_cases h : n^2 ≤ 6*j+2
  · exact edge_tail h
  by_cases h' : 2*n^2*j + 2*n*(j+1) + n^3 < 8*j^2 + 8*(j+1)^2 + n^2
  · exact dense h'
  rcases (show i+1 ≤ j from hij).eq_or_lt with he|he
  · subst j
    exact h1 n i hi hs (lt_of_not_ge h) (le_of_not_gt h') hd
  · exact h2 n i j he hi hs (lt_of_not_ge h) (le_of_not_gt h') hd hc

end OMA.R_mo_435881_R2
