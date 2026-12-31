import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H2_R1_H2_R1
import Mathlib
/-!
# The Fan-Raspaud conjecture for graphs on ten vertices

The statement proved is H1 of the imported split: a bridgeless triangle-free cubic graph on
ten vertices that is not 3-edge-colourable has three perfect matchings with no edge common
to all three.

Scope. This is a small finite case and well known: the only such graph is the Petersen
graph, whose six perfect matchings have this property. Nothing is said about larger graphs,
which are H2 of the split, and the conjecture stays open. The argument does not use that
the graph is bridgeless or that it is not 3-edge-colourable, and it does not list graphs.

Outline. Counting edges that leave an odd set and Tutte's theorem give a perfect matching
M. Deleting M leaves a graph F in which every degree is two. If F has a perfect matching,
use it with M twice. Otherwise F consists of two cycles of length five, and each of two
different edges of M between them extends to a perfect matching of G whose other edges lie
in F. These two matchings and M have no common edge.
-/

namespace FanTen

open SimpleGraph BergeFulkersonConjecture

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Free : Prop := ¬ ∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a

def hits (S : Finset V) (x : V) : ℕ := ∑ y ∈ S, if G.Adj x y then 1 else 0

def cut (S : Finset V) : ℕ := ∑ x ∈ S, hits G Sᶜ x

def Triple : Prop :=
  ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
    ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

end FanTen

namespace FanTen

open SimpleGraph BergeFulkersonConjecture Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Incidence counts, following EIGHT.
omit [DecidableEq V] in
lemma full (x : V) : hits G univ x = G.degree x := by
  rw [hits, sum_boole, Nat.cast_id, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]

omit [DecidableEq V] in
lemma total {k : ℕ} (reg : ∀ x, G.degree x = k) (S : Finset V) :
    ∑ x, hits G S x = S.card * k := by
  unfold hits
  rw [sum_comm]
  have h (y : V) : (∑ x, if G.Adj x y then 1 else 0 : ℕ) = k := by
    convert (full G y).trans (reg y) using 1
    exact sum_congr rfl fun x _ => if_congr (G.adj_comm x y) rfl rfl
  simp [h]

lemma cut_compl (S : Finset V) : cut G Sᶜ = cut G S := by
  unfold cut hits
  rw [compl_compl, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => if_congr (G.adj_comm y x) rfl rfl

-- Each odd component of the deletion charges at least k incidences to the deleted set.
lemma matching_of_cuts {k : ℕ} (hk : 0 < k) (reg : ∀ x, G.degree x = k)
    (bound : ∀ S : Finset V, Odd S.card → k ≤ cut G S) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply SimpleGraph.tutte.mpr
  intro u h
  let H := (⊤ : G.Subgraph).deleteVerts u
  let C := H.coe.oddComponents.toFinset
  let S := fun c : H.coe.ConnectedComponent => (Subtype.val '' c.supp).toFinset
  have dis : Set.PairwiseDisjoint (↑C) S := by
    intro c _ d _ hcd
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨v, hv, rfl⟩ := Set.mem_toFinset.mp hx
    obtain ⟨w, hw, he⟩ := Set.mem_toFinset.mp hy
    have hwv : w = v := Subtype.ext he
    subst w
    exact hcd (ConnectedComponent.eq_of_common_vertex hv hw)
  have each (c) (hc : c ∈ C) : k ≤ ∑ x ∈ S c, hits G u.toFinset x := by
    have odd : Odd (S c).card := by
      unfold S
      rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (show c ∈ H.coe.oddComponents from Set.mem_toFinset.mp hc)
    refine (bound (S c) odd).trans_eq (sum_congr rfl ?_)
    intro x hx
    have hx' : x ∈ Subtype.val '' c.supp := Set.mem_toFinset.mp hx
    have xv : x ∈ H.verts := by
      obtain ⟨v, _, rfl⟩ := hx'
      exact v.property
    symm
    apply sum_subset
    · intro y hy
      apply mem_compl.mpr
      intro hys
      obtain ⟨v, _, rfl⟩ := Set.mem_toFinset.mp hys
      exact v.property.2 (Set.mem_toFinset.mp hy)
    · intro y hy hnu
      refine if_neg fun a => mem_compl.mp hy (Set.mem_toFinset.mpr ?_)
      have yn : y ∉ u := fun h' => hnu (Set.mem_toFinset.mpr h')
      exact ConnectedComponent.mem_coe_supp_of_adj hx' ⟨trivial, yn⟩
        (Subgraph.deleteVerts_adj.mpr ⟨trivial, xv.2, trivial, yn, a⟩)
  have upper : C.card * k ≤ u.toFinset.card * k := by
    have hs := sum_le_sum each
    rw [sum_const, smul_eq_mul, ← sum_biUnion dis] at hs
    rw [← total G reg]
    exact hs.trans (sum_le_sum_of_subset (subset_univ _))
  change u.ncard < H.coe.oddComponents.ncard at h
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card'] at h
  exact (Nat.not_lt_of_ge upper) (Nat.mul_lt_mul_of_pos_right h hk)

-- We can take a deficient odd cut on the smaller side.
lemma small_cut {k : ℕ} (hk : 0 < k) (reg : ∀ x, G.degree x = k)
    (hn : Fintype.card V = 10) (no : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ S : Finset V, Odd S.card ∧ S.card ≤ 5 ∧ cut G S < k := by
  have h : ¬ ∀ S : Finset V, Odd S.card → k ≤ cut G S :=
    fun b => no (matching_of_cuts G hk reg b)
  push Not at h
  obtain ⟨S, ho, hs⟩ := h
  by_cases h5 : S.card ≤ 5
  · exact ⟨S, ho, h5, hs⟩
  have hcard := card_le_univ S
  obtain ⟨j,hj⟩ := ho
  refine ⟨Sᶜ, ⟨4 - j, ?_⟩, ?_, ?_⟩
  · rw [card_compl]
    omega
  · rw [card_compl]
    omega
  · rwa [cut_compl]

lemma inside {S : Finset V} {x : V} (h : hits G Sᶜ x = 0) : G.neighborFinset x ⊆ S := by
  intro y hy
  by_contra hn
  rw [hits, sum_boole, Nat.cast_id, card_eq_zero] at h
  have hm := mem_filter.mpr ⟨mem_compl.mpr hn, (G.mem_neighborFinset x y).mp hy⟩
  rw [h] at hm
  exact notMem_empty _ hm

-- Among k vertices at least one has no outgoing incidence if the cut has size below k.
lemma find_inside {S T : Finset V} (sub : T ⊆ S) (h : cut G S < T.card) :
    ∃ x ∈ T, G.neighborFinset x ⊆ S := by
  by_contra! hn
  have lb : ∑ _x ∈ T, (1 : ℕ) ≤ ∑ x ∈ T, hits G Sᶜ x :=
    sum_le_sum fun x hx => Nat.pos_of_ne_zero (fun he => hn x hx (inside G he))
  simp only [sum_const, smul_eq_mul, mul_one] at lb
  exact h.not_ge (lb.trans (sum_le_sum_of_subset sub))

lemma cut_size {k : ℕ} (reg : ∀ x, G.degree x = k) (hk : k ≤ 3)
    (ht : Free G) (S : Finset V) (ho : Odd S.card) (hs : cut G S < k) :
    k + k ≤ S.card := by
  have hcard : k ≤ S.card := by
    by_contra h
    obtain ⟨j, hj⟩ := ho
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    have hsum : hits G {x} x + hits G ({x} : Finset V)ᶜ x = k := by
      unfold hits
      rw [sum_add_sum_compl]
      exact (full G x).trans (reg x)
    rw [cut, sum_singleton] at hs
    have hz : hits G {x} x = 0 := by simp [hits]
    omega
  obtain ⟨x, _, hx⟩ := find_inside G (Subset.refl S) (hs.trans_le hcard)
  obtain ⟨y, hy, hy'⟩ := find_inside G hx (by rwa [card_neighborFinset_eq_degree, reg])
  have dis : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
    refine disjoint_left.mpr fun z hz hz' => ht ⟨x,y,z, (G.mem_neighborFinset _ _).mp hy,
      (G.mem_neighborFinset _ _).mp hz', ((G.mem_neighborFinset _ _).mp hz).symm⟩
  have h := card_le_card (union_subset hx hy')
  rwa [card_union_of_disjoint dis, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree, reg, reg] at h

lemma cubic_matching (hc : IsCubic G) (ht : Free G) (hn : Fintype.card V = 10) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  by_contra no
  obtain ⟨S, ho, hs, h⟩ := small_cut G (by decide : 0 < 3) hc hn no
  have := cut_size G hc (by decide) ht S ho h
  omega

lemma even_cut (reg : ∀ x, G.degree x = 2) (S : Finset V) : Even (cut G S) := by
  have hdeg (v : (↑S : Set V)) : (G.induce (↑S : Set V)).degree v = hits G S v := by
    rw [← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype (· ∈ (↑S : Set V))),
      hits, sum_boole, Nat.cast_id]
    congr 1
    ext
    simp [and_comm]
  have h := (G.induce (↑S : Set V)).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at h
  have hi : ∑ x ∈ S, hits G S x = 2 * (G.induce (↑S : Set V)).edgeFinset.card := by
    rw [← sum_attach S]
    exact h
  have t := total G reg S
  rw [← sum_add_sum_compl S, hi] at t
  rw [← cut_compl]
  unfold cut
  rw [compl_compl]
  exact ⟨S.card - (G.induce (↑S : Set V)).edgeFinset.card, by omega⟩

lemma closed_of_zero (S : Finset V) (hz : cut G S = 0) :
    ∀ x ∈ S, G.neighborFinset x ⊆ S := by
  intro x hx
  apply inside
  exact Nat.eq_zero_of_le_zero ((single_le_sum (f := hits G Sᶜ) (fun _ _ => Nat.zero_le _) hx).trans_eq hz)

lemma two_sides (reg : ∀ x, G.degree x = 2) (ht : Free G) (hn : Fintype.card V = 10)
    (no : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ S : Finset V, S.card = 5 ∧ Sᶜ.card = 5 ∧
      (∀ x ∈ S, G.neighborFinset x ⊆ S) ∧ (∀ x ∈ Sᶜ, G.neighborFinset x ⊆ Sᶜ) := by
  obtain ⟨S, ho, hs, h⟩ := small_cut G (by decide : 0 < 2) reg hn no
  have hl := cut_size G reg (by decide) ht S ho h
  obtain ⟨j, hj⟩ := ho
  obtain ⟨k, hk⟩ := even_cut G reg S
  have h5 : S.card = 5 := by omega
  have hz : cut G S = 0 := by omega
  exact ⟨S, h5, by rw [card_compl, hn, h5], closed_of_zero G S hz,
    closed_of_zero G Sᶜ ((cut_compl G S).trans hz)⟩

-- There are two different crossing edges, oriented from S to its complement.
lemma crossings (hc : IsCubic G) (ht : Free G) (S : Finset V) (hs : S.card = 5) :
    ∃ x ∈ S, ∃ y ∈ Sᶜ, ∃ z ∈ S, ∃ w ∈ Sᶜ,
      G.Adj x y ∧ G.Adj z w ∧ s(x,y) ≠ s(z,w) := by
  have lb : 3 ≤ cut G S := by
    by_contra! h
    have := cut_size G hc (by decide) ht S (by rw [hs]; decide) h
    omega
  let A := (S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2
  have count : cut G S = A.card := by
    have h := sum_product S Sᶜ (fun p => if G.Adj p.1 p.2 then (1 : ℕ) else 0)
    rw [sum_boole, Nat.cast_id] at h
    exact h.symm
  obtain ⟨⟨x,y⟩, hxy, ⟨z,w⟩, hzw, hne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨h₁, a⟩ := mem_filter.mp hxy
  obtain ⟨h₂, b⟩ := mem_filter.mp hzw
  obtain ⟨hx,hy⟩ := mem_product.mp h₁
  obtain ⟨hz,hw⟩ := mem_product.mp h₂
  refine ⟨x,hx,y,hy,z,hz,w,hw,a,b, fun he => ?_⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hne rfl
  · exact mem_compl.mp hw hx

-- Deleting any designated vertex from a closed five-set leaves two disjoint edges.
lemma pair_four (reg : ∀ x, G.degree x = 2) (S : Finset V) (hs : S.card = 5)
    (closed : ∀ x ∈ S, G.neighborFinset x ⊆ S) (x : V) (hx : x ∈ S) :
    ∃ f : V → V, ∀ v ∈ S, v ≠ x →
      f v ∈ S ∧ f v ≠ x ∧ G.Adj v (f v) ∧ f (f v) = v := by
  have nc (v : V) : (G.neighborFinset v).card = 2 :=
    (G.card_neighborFinset_eq_degree v).trans (reg v)
  let T := S \ insert x (G.neighborFinset x)
  have ht : T.card = 2 := by
    unfold T
    rw [card_sdiff_of_subset (insert_subset hx (closed x hx)),
      card_insert_of_notMem (by simp), nc, hs]
  obtain ⟨c,d,cd,hT⟩ := card_eq_two.mp ht
  have tc : c ∈ T := by simp [hT]
  have td : d ∈ T := by simp [hT]
  have hex (u v : V) (hu : u ∈ T) (ht' : T = {u,v}) :
      ∃ a ∈ G.neighborFinset x, G.Adj u a := by
    obtain ⟨a, ha, av⟩ := exists_mem_ne (show 1 < (G.neighborFinset u).card by rw [nc]; decide) v
    have ua := (G.mem_neighborFinset _ _).mp ha
    have hu' := mem_sdiff.mp hu
    refine ⟨a, ?_, ua⟩
    by_contra na
    have ax : a ≠ x := by
      rintro rfl
      exact hu'.2 (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr ua.symm))
    have at' : a ∈ T := mem_sdiff.mpr ⟨closed u hu'.1 ha, by simp [ax, na]⟩
    simp [ht', ua.ne.symm, av] at at'
  obtain ⟨a, ha, ca⟩ := hex c d tc hT
  obtain ⟨b, hb, db⟩ := hex d c td (hT.trans (pair_comm c d))
  have xa := (G.mem_neighborFinset x a).mp ha
  have xb := (G.mem_neighborFinset x b).mp hb
  obtain ⟨cs, cn⟩ := mem_sdiff.mp tc
  obtain ⟨ds, dn⟩ := mem_sdiff.mp td
  simp only [mem_insert, not_or] at cn dn
  have cx := cn.1
  have dx := dn.1
  have cb : c ≠ b := fun h => cn.2 (h.symm ▸ hb)
  have da : d ≠ a := fun h => dn.2 (h.symm ▸ ha)
  have ab : a ≠ b := by
    rintro rfl
    have sub : ({c,d,x} : Finset V) ⊆ G.neighborFinset a := by
      simp [insert_subset_iff, ca.symm, db.symm, xa.symm]
    have := card_le_card sub
    simp [cd, cx, dx, nc] at this
  have cover : ({c,a,d,b,x} : Finset V) = S := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, cs, ds, hx, closed x hx ha, closed x hx hb]
    · simp [hs, ca.ne, cd, cb, cx, da.symm, ab, xa.ne.symm, db.ne, dx, xb.ne.symm]
  let f := fun v => if v = c then a else if v = a then c else if v = d then b else d
  refine ⟨f, fun v hv vx => ?_⟩
  rw [← cover] at hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    first | contradiction | simp [f, ca, ca.symm, db, db.symm, cs, ds, closed x hx ha,
      closed x hx hb, cx, dx, xa.ne.symm, xb.ne.symm, ca.ne.symm, cd.symm, da, cb.symm,
      ab.symm, db.ne.symm]

-- A partner function is a matching once it is involutive and follows graph edges.
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma of_partners (f : V → V) (h : ∀ v, G.Adj v (f v) ∧ f (f v) = v) :
    ∃ N : G.Subgraph, N.IsPerfectMatching ∧ ∀ v w, N.Adj v w → f v = w := by
  let N : G.Subgraph :=
    { verts := Set.univ
      Adj := fun v w => f v = w
      adj_sub := by
        intro v w he
        exact he ▸ (h v).1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        intro v w he
        rw [← he]
        exact (h v).2⟩ }
  refine ⟨N, Subgraph.isPerfectMatching_iff.mpr ?_, fun _ _ he => he⟩
  exact fun v => ⟨f v, rfl, fun w he => Eq.symm he⟩

-- Use just the selected edge outside F.
omit [DecidableRel G.Adj] in
lemma extend (M : G.Subgraph) (F : SimpleGraph V) [DecidableRel F.Adj]
    (sub : ∀ {a b}, F.Adj a b → G.Adj a b ∧ ¬ M.Adj a b)
    (reg : ∀ x, F.degree x = 2) (S : Finset V) (hs : S.card = 5) (ht : Sᶜ.card = 5)
    (cl : ∀ x ∈ S, F.neighborFinset x ⊆ S) (ct : ∀ x ∈ Sᶜ, F.neighborFinset x ⊆ Sᶜ)
    (x y : V) (hx : x ∈ S) (hy : y ∈ Sᶜ) (xy : G.Adj x y) :
    ∃ N : G.Subgraph, N.IsPerfectMatching ∧ ∀ e, e ∈ M.edgeSet → e ∈ N.edgeSet → e = s(x,y) := by
  obtain ⟨f,hf⟩ := pair_four F reg S hs cl x hx
  obtain ⟨g,hg⟩ := pair_four F reg Sᶜ ht ct y hy
  have yn := mem_compl.mp hy
  let p := fun v => if v ∈ S then (if v = x then y else f v) else (if v = y then x else g v)
  have hp (v : V) : G.Adj v (p v) ∧ p (p v) = v ∧ (M.Adj v (p v) → s(v,p v) = s(x,y)) := by
    by_cases hv : v ∈ S
    · by_cases he : v = x
      · subst v
        simp [p, hx, yn, xy]
      obtain ⟨ha, hb, hc, hd⟩ := hf v hv he
      have hfv : p v = f v := by simp [p, hv, he]
      rw [hfv]
      exact ⟨(sub hc).1, by simp [p, ha, hb, hd], fun a => ((sub hc).2 a).elim⟩
    · by_cases he : v = y
      · subst v
        simp [p, hx, yn, xy.symm, Sym2.eq_swap (a := y) (b := x)]
      obtain ⟨ha, hb, hc, hd⟩ := hg v (mem_compl.mpr hv) he
      have hgv : p v = g v := by simp [p, hv, he]
      rw [hgv]
      exact ⟨(sub hc).1, by simp [p, mem_compl.mp ha, hb, hd], fun a => ((sub hc).2 a).elim⟩
  obtain ⟨N, hN, h⟩ := of_partners G p fun v => ⟨(hp v).1, (hp v).2.1⟩
  refine ⟨N, hN, Sym2.ind fun v w hm hn => ?_⟩
  have hw := h v w (Subgraph.mem_edgeSet.mp hn)
  subst w
  exact (hp v).2.2 (Subgraph.mem_edgeSet.mp hm)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma assemble (M N P : G.Subgraph) (hm : M.IsPerfectMatching)
    (hn : N.IsPerfectMatching) (hp : P.IsPerfectMatching)
    (empty : ∀ e, e ∈ M.edgeSet → e ∈ N.edgeSet → e ∈ P.edgeSet → False) :
    Triple G := by
  refine ⟨fun i => if i = 0 then M else if i = 1 then N else P, ?_, ?_⟩
  · intro i
    change (if i = 0 then M else if i = 1 then N else P).IsPerfectMatching
    split
    · exact hm
    · split <;> assumption
  · rintro e ⟨a,b,c⟩
    exact empty e a b c

theorem ten (hn : Fintype.card V = 10) (hc : IsCubic G) (ht : Free G) : Triple G := by
  classical
  obtain ⟨M, hm⟩ := cubic_matching G hc ht hn
  let F := G \ M.spanningCoe
  have sub {a b} : F.Adj a b → G.Adj a b ∧ ¬ M.Adj a b := fun h => h
  have reg (x : V) : F.degree x = 2 := by
    have d : M.spanningCoe.degree x = 1 :=
      degree_eq_one_iff_existsUnique_adj.mpr (Subgraph.isPerfectMatching_iff.mp hm x)
    have le : M.spanningCoe.neighborFinset x ⊆ G.neighborFinset x :=
      fun y hy => (G.mem_neighborFinset x y).mpr
        (M.adj_sub ((M.spanningCoe.mem_neighborFinset x y).mp hy))
    unfold F
    rw [← card_neighborFinset_eq_degree, neighborFinset_sdiff, card_sdiff_of_subset le,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hc x, d]
  by_cases h : ∃ N : F.Subgraph, N.IsPerfectMatching
  · obtain ⟨N,hN⟩ := h
    have le : N.spanningCoe ≤ G := fun _ _ a => (sub (N.adj_sub a)).1
    have hp := (Subgraph.IsPerfectMatching.toSubgraph_iff le).mpr hN
    refine assemble G M _ M hm hp hm (Sym2.ind fun x y a b _ => ?_)
    have adj : N.Adj x y := Subgraph.mem_edgeSet.mp b
    exact (sub (N.adj_sub adj)).2 (Subgraph.mem_edgeSet.mp a)
  have tf : Free F := by
    rintro ⟨x,y,z,a,b,c⟩
    exact ht ⟨x,y,z,(sub a).1,(sub b).1,(sub c).1⟩
  obtain ⟨S,hs,ht',cl,ct⟩ := two_sides F reg tf hn h
  obtain ⟨x,hx,y,hy,z,hz,w,hw,a,b,ne⟩ := crossings G hc ht S hs
  obtain ⟨N,hN,h₁⟩ := extend G M F sub reg S hs ht' cl ct x y hx hy a
  obtain ⟨P,hP,h₂⟩ := extend G M F sub reg S hs ht' cl ct z w hz hw b
  exact assemble G M N P hm hN hP fun e hM u v =>
    ne ((h₁ e hM u).symm.trans (h₂ e hM v))

end FanTen

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ hn _ hc _ _ ht
  exact FanTen.ten G hn hc ht
