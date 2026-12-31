import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1
import Mathlib


-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2.R1 of step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2
-- Credit: @zepedroc

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical symmDiff

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1

-- The Veblen decomposition and cycle lift below are adapted from @sovrana's
-- reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.

-- Bermond–Jackson–Jaeger (1983), Theorem 1, Sections 3.2 and 3.4.

/-- A graph with an edge in which every degree is even contains a cycle: the last vertex of a
longest path has a second neighbour, which must lie on the path. -/
private lemma exists_cycle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hev : ∀ v, Even (G.degree v)) {a b : V} (hab : G.Adj a b) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
  classical
  by_contra hno
  push Not at hno
  have hac : G.IsAcyclic := fun u c hc => hno u c hc
  let P : ℕ → Prop := fun n => ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = n
  have hbound : ∀ n, P n → n ≤ Fintype.card V := by
    rintro n ⟨u, v, p, hp, rfl⟩
    exact hp.length_lt.le
  have h1 : P 1 := ⟨a, b, Walk.cons hab Walk.nil, by simp [hab.ne], by simp⟩
  have hN : P (Nat.findGreatest P (Fintype.card V)) := Nat.findGreatest_spec (hbound 1 h1) h1
  have hN1 : 1 ≤ Nat.findGreatest P (Fintype.card V) := Nat.le_findGreatest (hbound 1 h1) h1
  obtain ⟨u, v, p, hp, hlen⟩ := hN
  have hnil : ¬ p.Nil := by
    intro h
    rw [← Walk.length_eq_zero_iff] at h
    omega
  have hpen : G.Adj p.penultimate v := p.adj_penultimate hnil
  have hmem : p.penultimate ∈ G.neighborFinset v := by
    rw [mem_neighborFinset]; exact hpen.symm
  have hpos : 0 < G.degree v := by
    rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨_, hmem⟩
  have h2 : 1 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    obtain ⟨k, hk⟩ := hev v
    omega
  obtain ⟨w, hw, hwne⟩ := exists_mem_ne h2 p.penultimate
  rw [mem_neighborFinset] at hw
  by_cases hws : w ∈ p.support
  · exact hwne (hac.eq_penultimate_of_adj_end hp hw hws)
  · have hp' : (p.concat hw).IsPath := hp.concat hws hw
    have hP : P (p.length + 1) := ⟨u, w, p.concat hw, hp', by simp⟩
    have hle := hbound _ hP
    exact Nat.findGreatest_is_greatest (by omega) hle hP

/-- Deleting the edges of a closed trail keeps every degree even. -/
private lemma even_degree_delete {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hev : ∀ v, Even (G.degree v)) {u : V} (c : G.Walk u u)
    (hc : c.IsTrail) [DecidableRel (G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).Adj] (x : V) :
    Even ((G.deleteEdges (c.edges.toFinset : Set (Sym2 V))).degree x) := by
  set S : Finset (Sym2 V) := c.edges.toFinset with hS
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rw [hS, List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hcnt : Even (c.edges.countP fun e => decide (x ∈ e)) :=
    (hc.even_countP_edges_iff x).mpr (fun h => absurd rfl h)
  have hcnt' : (c.edges.countP fun e => decide (x ∈ e)) = (S.filter (x ∈ ·)).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hc.edges_nodup.filter _),
      hS, List.toFinset_filter]
    simp
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, edgeFinset_deleteEdges]
  have hfs : (G.edgeFinset \ S).filter (x ∈ ·) = (G.edgeFinset.filter (x ∈ ·)) \ (S.filter (x ∈ ·)) := by
    ext e; simp only [mem_filter, mem_sdiff]; tauto
  have hfsub : S.filter (x ∈ ·) ⊆ G.edgeFinset.filter (x ∈ ·) := filter_subset_filter _ hsub
  rw [hfs, card_sdiff_of_subset hfsub, ← hcnt']
  have hA : Even (G.edgeFinset.filter (x ∈ ·)).card := by
    rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]; exact hev x
  have hle : (c.edges.countP fun e => decide (x ∈ e)) ≤ (G.edgeFinset.filter (x ∈ ·)).card := by
    rw [hcnt']; exact card_le_card hfsub
  exact (Nat.even_sub hle).mpr (iff_of_true hA hcnt)

/-- Veblen's theorem, as a cycle cover: induction on the number of edges. -/
private theorem veblen {V : Type} [Fintype V] [DecidableEq V] : ∀ (n : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj], #G.edgeFinset = n → (∀ v, Even (G.degree v)) →
      ∃ C : Multiset (Cycle G), Arxiv.«2607.06396».IsCycleCover G C ∧
        Arxiv.«2607.06396».totalLength C ≤ #G.edgeFinset := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ hn hev
  classical
  by_cases hE : G.edgeFinset = ∅
  · exact ⟨0, (Arxiv.«2607.06396».isCycleCover_zero_iff G).mpr hE, by simp⟩
  obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hE
  induction e using Sym2.ind with
  | _ a b =>
  have hab : G.Adj a b := mem_edgeFinset.mp he
  obtain ⟨u, c, hc⟩ := exists_cycle G hev hab
  set S : Finset (Sym2 V) := c.edges.toFinset with hS
  set G' := G.deleteEdges (S : Set (Sym2 V)) with hG'
  have hsub : S ⊆ G.edgeFinset := by
    intro e he
    rw [hS, List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (c.edges_subset_edgeSet he)
  have hScard : #S = c.length := by
    rw [hS, List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hE' : G'.edgeFinset = G.edgeFinset \ S := by
    convert edgeFinset_deleteEdges (G := G) S
  have hcard' : #G'.edgeFinset + c.length = #G.edgeFinset := by
    rw [hE', card_sdiff_of_subset hsub, hScard]
    have := card_le_card hsub
    omega
  have hev' : ∀ v, Even (G'.degree v) := fun v => even_degree_delete G hev c hc.isTrail v
  obtain ⟨C', hC', hlen'⟩ := ih #G'.edgeFinset (by omega) G' rfl hev'
  have hle : G' ≤ G := deleteEdges_le _
  let f : Cycle G' → Cycle G := fun d => ⟨d.base, d.walk.mapLe hle, (Walk.isCycle_mapLe hle).mpr d.isCycle⟩
  refine ⟨⟨u, c, hc⟩ ::ₘ C'.map f, ?_, ?_⟩
  · intro e he
    by_cases heS : e ∈ S
    · refine ⟨⟨u, c, hc⟩, Multiset.mem_cons_self _ _, ?_⟩
      rw [hS, List.mem_toFinset] at heS
      exact heS
    · have he' : e ∈ G'.edgeFinset := by rw [hE']; exact mem_sdiff.mpr ⟨he, heS⟩
      obtain ⟨d, hd, hed⟩ := hC' e he'
      refine ⟨f d, Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem f hd), ?_⟩
      show e ∈ (d.walk.mapLe hle).edges
      rw [Walk.edges_mapLe_eq_edges]; exact hed
  · have hmap : Arxiv.«2607.06396».totalLength (C'.map f) = Arxiv.«2607.06396».totalLength C' := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      exact Walk.length_mapLe hle d.walk
    have hcons : Arxiv.«2607.06396».totalLength (⟨u, c, hc⟩ ::ₘ C'.map f) =
        c.length + Arxiv.«2607.06396».totalLength (C'.map f) := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_cons, Multiset.sum_cons]
      rfl
    rw [hcons, hmap]
    omega

/-- An edge set of `G` in which every vertex meets an even number of edges is covered by cycles of
`G` of total length at most its size (Veblen applied to the spanning subgraph it forms). -/
private lemma even_set_cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset)
    (hev : ∀ v, Even (S.filter (v ∈ ·)).card) :
    ∃ C : Multiset (Cycle G), (∀ e ∈ S, ∃ c ∈ C, e ∈ c.edges) ∧
      Arxiv.«2607.06396».totalLength C ≤ #S := by
  classical
  obtain ⟨H, hle, hHset⟩ : ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet = (S : Set (Sym2 V)) := by
    refine ⟨SimpleGraph.fromEdgeSet (S : Set (Sym2 V)), ?_, ?_⟩
    · intro a b hab
      rw [fromEdgeSet_adj] at hab
      exact mem_edgeFinset.mp (hS hab.1)
    · ext e
      rw [edgeSet_fromEdgeSet]
      constructor
      · intro h; exact h.1
      · intro h
        refine ⟨h, ?_⟩
        exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hS h))
  have hHE : H.edgeFinset = S := by
    ext e; rw [mem_edgeFinset, hHset]; simp
  have hdeg : ∀ v, Even (H.degree v) := by
    intro v
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, hHE]
    exact hev v
  obtain ⟨C, hC, hlen⟩ := veblen _ H rfl hdeg
  let f : Cycle H → Cycle G := fun d =>
    ⟨d.base, d.walk.mapLe hle, (Walk.isCycle_mapLe hle).mpr d.isCycle⟩
  refine ⟨C.map f, ?_, ?_⟩
  · intro e he
    obtain ⟨d, hd, hed⟩ := hC e (mem_edgeFinset.mpr (by rw [hHset]; exact he))
    refine ⟨f d, Multiset.mem_map_of_mem f hd, ?_⟩
    show e ∈ (d.walk.mapLe hle).edges
    rw [Walk.edges_mapLe_eq_edges]; exact hed
  · have hmap : Arxiv.«2607.06396».totalLength (C.map f) = Arxiv.«2607.06396».totalLength C := by
      simp only [Arxiv.«2607.06396».totalLength, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro d _
      exact Walk.length_mapLe hle d.walk
    rw [hmap]
    calc _ ≤ _ := hlen
      _ = #S := by congr 1

private lemma even_card_symmDiff {E : Type*} [DecidableEq E] {S T : Finset E}
    (h : Even (S.card + T.card)) : Even (S ∆ T).card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm T S]
    have h₁ := Finset.card_le_card (Finset.inter_subset_left : S ∩ T ⊆ S)
    have h₂ := Finset.card_le_card (Finset.inter_subset_right : S ∩ T ⊆ T)
    rw [Nat.even_iff] at *
    omega
  · exact Finset.disjoint_left.mpr fun e he₁ he₂ => (Finset.mem_sdiff.mp he₁).2 (Finset.mem_sdiff.mp he₂).1

private lemma even_filter_symmDiff {E : Type*} [DecidableEq E] (S T : Finset E)
    (p : E → Prop) [DecidablePred p] (hS : Even (S.filter p).card)
    (hT : Even (T.filter p).card) : Even ((S ∆ T).filter p).card := by
  have h : (S ∆ T).filter p = S.filter p ∆ T.filter p := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [h]
  exact even_card_symmDiff (hS.add hT)

private lemma cover_of_three_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T U : Finset (Sym2 V))
    (hS : S ⊆ G.edgeFinset) (hT : T ⊆ G.edgeFinset) (hU : U ⊆ G.edgeFinset)
    (pS : ∀ v, Even (S.filter (v ∈ ·)).card) (pT : ∀ v, Even (T.filter (v ∈ ·)).card)
    (pU : ∀ v, Even (U.filter (v ∈ ·)).card)
    (hcover : ∀ e ∈ G.edgeFinset, e ∈ S ∨ e ∈ T ∨ e ∈ U) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      totalLength C ≤ S.card + T.card + U.card := by
  obtain ⟨Cs, hs, ls⟩ := even_set_cover G S hS pS
  obtain ⟨Ct, ht, lt⟩ := even_set_cover G T hT pT
  obtain ⟨Cu, hu, lu⟩ := even_set_cover G U hU pU
  refine ⟨Cs + Ct + Cu, ?_, ?_⟩
  · intro e he
    rcases hcover e he with he | he | he
    · obtain ⟨c, hc, hce⟩ := hs e he
      exact ⟨c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hc))), hce⟩
    · obtain ⟨c, hc, hce⟩ := ht e he
      exact ⟨c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hc))), hce⟩
    · obtain ⟨c, hc, hce⟩ := hu e he
      exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
  · simp only [totalLength, Multiset.map_add, Multiset.sum_add] at *
    omega

-- The six sums other than A split into two bases. Both cover every edge.
-- Counting both triples together gives multiplicity three on A and four off A.
private lemma two_triples {E : Type*} [DecidableEq E] (F A B C : Finset E)
    (hA : A ⊆ F) (hB : B ⊆ F) (hC : C ⊆ F)
    (hcover : ∀ e ∈ F, e ∈ A ∨ e ∈ B ∨ e ∈ C) :
    (∀ e ∈ F, e ∈ B ∨ e ∈ C ∨ e ∈ A ∆ B) ∧
    (∀ e ∈ F, e ∈ B ∆ C ∨ e ∈ A ∆ C ∨ e ∈ (A ∆ B) ∆ C) ∧
    B.card + C.card + (A ∆ B).card +
        ((B ∆ C).card + (A ∆ C).card + ((A ∆ B) ∆ C).card) + A.card = 4 * F.card := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_symmDiff]
    have := hcover e he
    tauto
  · intro e he
    simp only [Finset.mem_symmDiff]
    have := hcover e he
    tauto
  · have hs (X Y : Finset E) (hx : X ⊆ F) (hy : Y ⊆ F) : X ∆ Y ⊆ F :=
      Finset.symmDiff_subset_union.trans (Finset.union_subset hx hy)
    rw [Finset.card_eq_sum_ite hB, Finset.card_eq_sum_ite hC,
      Finset.card_eq_sum_ite (hs A B hA hB), Finset.card_eq_sum_ite (hs B C hB hC),
      Finset.card_eq_sum_ite (hs A C hA hC), Finset.card_eq_sum_ite (hs _ _ (hs A B hA hB) hC),
      Finset.card_eq_sum_ite hA]
    simp only [← Finset.sum_add_distrib]
    rw [show 4 * F.card = ∑ _e ∈ F, 4 by simp [Nat.mul_comm]]
    apply Finset.sum_congr rfl
    intro e he
    have hm := hcover e he
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;>
      simp_all [Finset.mem_symmDiff]

private theorem cover_of_large_even_set {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B C : Finset (Sym2 V))
    (hA : A ⊆ G.edgeFinset) (hB : B ⊆ G.edgeFinset) (hC : C ⊆ G.edgeFinset)
    (pA : ∀ v, Even (A.filter (v ∈ ·)).card) (pB : ∀ v, Even (B.filter (v ∈ ·)).card)
    (pC : ∀ v, Even (C.filter (v ∈ ·)).card)
    (hcover : ∀ e ∈ G.edgeFinset, e ∈ A ∨ e ∈ B ∨ e ∈ C)
    (hlarge : 2 * G.edgeFinset.card ≤ 3 * A.card) :
    ∃ D : Multiset (Cycle G), IsCycleCover G D ∧ 3 * totalLength D ≤ 5 * G.edgeFinset.card := by
  classical
  have hs {X Y : Finset (Sym2 V)} (hx : X ⊆ G.edgeFinset) (hy : Y ⊆ G.edgeFinset) :
      X ∆ Y ⊆ G.edgeFinset := Finset.symmDiff_subset_union.trans (Finset.union_subset hx hy)
  have hp {X Y : Finset (Sym2 V)} (hx : ∀ v, Even (X.filter (v ∈ ·)).card)
      (hy : ∀ v, Even (Y.filter (v ∈ ·)).card) (v : V) : Even (((X ∆ Y).filter (v ∈ ·)).card) :=
    even_filter_symmDiff X Y (v ∈ ·) (hx v) (hy v)
  obtain ⟨hc₁, hc₂, hsum⟩ := two_triples G.edgeFinset A B C hA hB hC hcover
  obtain ⟨D₁, hd₁, l₁⟩ := cover_of_three_even G B C (A ∆ B) hB hC (hs hA hB) pB pC (hp pA pB) hc₁
  obtain ⟨D₂, hd₂, l₂⟩ := cover_of_three_even G (B ∆ C) (A ∆ C) ((A ∆ B) ∆ C)
    (hs hB hC) (hs hA hC) (hs (hs hA hB) hC) (hp pB pC) (hp pA pC) (hp (hp pA pB) pC) hc₂
  by_cases h : totalLength D₁ ≤ totalLength D₂
  · exact ⟨D₁, hd₁, by omega⟩
  · exact ⟨D₂, hd₂, by omega⟩

private def crosses {V : Type} [DecidableEq V] (U : Finset V) (e : Sym2 V) : Prop :=
  ¬ (e.map (fun v => decide (v ∈ U))).IsDiag

private lemma crosses_mk {V : Type} [DecidableEq V] {U : Finset V} {u v : V} :
    crosses U s(u, v) ↔ (u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U) := by
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
    simp [crosses, Sym2.mk_isDiag_iff, hu, hv]

-- Adapted from @maha1's walk-crossing lemma in the Fan–Raspaud R3.H1 proof.
private lemma walk_crossing_edge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {x y : V} (p : G.Walk x y) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ e ∈ p.edges, crosses U e := by
  induction p with
  | nil => exact absurd hx hy
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ U
    · obtain ⟨e, he, hc⟩ := ih hb hy
      exact ⟨e, List.mem_cons_of_mem _ he, hc⟩
    · exact ⟨s(a, b), List.mem_cons_self, crosses_mk.mpr (Or.inl ⟨hx, hb⟩)⟩

private lemma cut_card_ne_one {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBridgeless) (U : Finset V) :
    (G.edgeFinset.filter (crosses U)).card ≠ 1 := by
  intro hcard
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hit : e ∈ G.edgeFinset.filter (crosses U) := by rw [he]; simp
  have aux {a b : V} (h : s(a, b) = e) (ha : a ∈ U) (hb : b ∉ U) : False := by
    have hmem : s(a, b) ∈ G.edgeFinset := by rw [h]; exact (Finset.mem_filter.mp hit).1
    have hadj : G.Adj a b := mem_edgeFinset.mp hmem
    have hp := hG s(a, b) hadj
    rw [isBridge_iff_forall_walk_mem_edges] at hp
    push Not at hp
    obtain ⟨p, hp⟩ := hp
    obtain ⟨f, hf, hc⟩ := walk_crossing_edge p ha hb
    have hfc : f ∈ G.edgeFinset.filter (crosses U) :=
      Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (p.edges_subset_edgeSet hf), hc⟩
    rw [he, Finset.mem_singleton] at hfc
    exact hp ((hfc.trans h.symm) ▸ hf)
  induction e using Sym2.ind with
  | h a b =>
    rcases crosses_mk.mp (Finset.mem_filter.mp hit).2 with hab | hba
    · exact aux rfl hab.1 hab.2
    · exact aux Sym2.eq_swap hba.1 hba.2

private def duplicatedEnds {E : Type} (F A : Finset E) : (↥F ⊕ ↥A) → E :=
  Sum.elim Subtype.val Subtype.val

private noncomputable def forgetCopies {E : Type} {F A : Finset E} (D : Finset (↥F ⊕ ↥A)) :
    Finset E := D.toLeft.map ⟨Subtype.val, Subtype.val_injective⟩ ∆
      D.toRight.map ⟨Subtype.val, Subtype.val_injective⟩

private lemma card_filter_duplicated {E : Type} {F A : Finset E} (D : Finset (↥F ⊕ ↥A))
    (p : E → Prop) :
    (D.filter (fun e => p (duplicatedEnds F A e))).card =
    ((D.toLeft.map ⟨Subtype.val, Subtype.val_injective⟩).filter p).card +
      ((D.toRight.map ⟨Subtype.val, Subtype.val_injective⟩).filter p).card := by
  classical
  have hL : (D.filter (fun e => p (duplicatedEnds F A e))).toLeft =
      D.toLeft.filter (fun e => p e.val) := by
    ext e
    rw [Finset.mem_toLeft, Finset.mem_filter, Finset.mem_filter, Finset.mem_toLeft]
    rfl
  have hR : (D.filter (fun e => p (duplicatedEnds F A e))).toRight =
      D.toRight.filter (fun e => p e.val) := by
    ext e
    rw [Finset.mem_toRight, Finset.mem_filter, Finset.mem_filter, Finset.mem_toRight]
    rfl
  rw [← Finset.card_toLeft_add_card_toRight, hL, hR]
  simp [Finset.filter_map]

private lemma even_forgetCopies {E : Type} {F A : Finset E} (D : Finset (↥F ⊕ ↥A))
    (p : E → Prop) (h : Even (D.filter (fun e => p (duplicatedEnds F A e))).card) :
    Even ((forgetCopies D).filter p).card := by
  classical
  rw [card_filter_duplicated] at h
  unfold forgetCopies
  convert even_card_symmDiff h using 2
  ext e
  simp only [Finset.mem_filter, Finset.mem_symmDiff]
  tauto

private lemma forgetCopies_subset {E : Type} {F A : Finset E} (hA : A ⊆ F)
    (D : Finset (↥F ⊕ ↥A)) : forgetCopies D ⊆ F := by
  apply Finset.symmDiff_subset_union.trans
  apply Finset.union_subset
  · intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    exact a.property
  · intro e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    exact hA a.property

private lemma mem_forgetCopies {E : Type} {F A : Finset E} (D : Finset (↥F ⊕ ↥A))
    {e : E} (he : e ∈ F) (hn : e ∉ A) (hD : Sum.inl ⟨e, he⟩ ∈ D) :
    e ∈ forgetCopies D := by
  apply Finset.mem_symmDiff.mpr
  left
  refine ⟨Finset.mem_map.mpr ⟨⟨e, he⟩, Finset.mem_toLeft.mpr hD, rfl⟩, ?_⟩
  intro hm
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hm
  exact hn a.property

private lemma univ_duplicated_cut {E : Type} (F A : Finset E) (p : E → Prop) :
    ((Finset.univ : Finset (↥F ⊕ ↥A)).filter (fun e => p (duplicatedEnds F A e))).card =
      (F.filter p).card + (A.filter p).card := by
  classical
  rw [card_filter_duplicated]
  congr 2
  · ext e
    simp
  · ext e
    simp

private lemma even_cut_of_even_incidence {V : Type} [DecidableEq V]
    (A : Finset (Sym2 V)) (U : Finset V) (hdiag : ∀ e ∈ A, ¬ e.IsDiag)
    (hdeg : ∀ v, Even (A.filter (v ∈ ·)).card) :
    Even (A.filter (crosses U)).card := by
  classical
  have hsum : Even (∑ v ∈ U, (A.filter (v ∈ ·)).card) :=
    Finset.sum_induction _ Even (fun _ _ => Even.add) (by simp) (fun v _ => hdeg v)
  let internal (e : Sym2 V) : Prop := ∀ v ∈ e, v ∈ U
  have hcount : (∑ v ∈ U, (A.filter (v ∈ ·)).card) =
      (A.filter (crosses U)).card + 2 * (A.filter internal).card := by
    have count (p : Sym2 V → Prop) [DecidablePred p] :
        (A.filter p).card = ∑ e ∈ A, if p e then 1 else 0 :=
      (Finset.sum_boole (R := ℕ) p A).symm
    simp only [count]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hdiag _ he
      have hind (v : V) : (if v ∈ s(a, b) then 1 else 0 : ℕ) =
          (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
        by_cases hva : v = a
        · simp [Sym2.mem_iff, hva, hab]
        · by_cases hvb : v = b <;> simp [Sym2.mem_iff, hva, hvb, hab.symm]
      have hint : internal s(a, b) ↔ a ∈ U ∧ b ∈ U := by
        simp only [internal, Sym2.mem_iff]
        constructor
        · exact fun h => ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩
        · rintro ⟨ha, hb⟩ _ (rfl | rfl) <;> assumption
      simp_rw [hind, Finset.sum_add_distrib]
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
        simp [crosses_mk, ha, hb, hint]
  rw [hcount, Nat.even_iff] at hsum
  rw [Nat.even_iff]
  omega

private lemma duplicated_cut_ne_one_or_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBridgeless) (A : Finset (Sym2 V))
    (hA : A ⊆ G.edgeFinset)
    (pA : ∀ v, Even (A.filter (v ∈ ·)).card)
    (hcut : ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
      (A.filter (crosses U)).Nonempty) (U : Finset V) :
    let c := ((Finset.univ : Finset (↥G.edgeFinset ⊕ ↥A)).filter
      (fun e => crosses U (duplicatedEnds G.edgeFinset A e))).card
    c ≠ 1 ∧ c ≠ 3 := by
  dsimp only
  rw [univ_duplicated_cut]
  have h₁ := cut_card_ne_one hG U
  have hle := Finset.card_le_card (Finset.filter_subset_filter (crosses U) hA)
  refine ⟨by omega, fun h₃ => ?_⟩
  have hn : (G.edgeFinset.filter (crosses U)).card = 3 ∨
      (G.edgeFinset.filter (crosses U)).card = 2 := by omega
  rcases hn with h | h
  · have := Finset.card_pos.mpr (hcut U h)
    omega
  · have hm := even_cut_of_even_incidence A U
      (fun e he => G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hA he))) pA
    rw [Nat.even_iff] at hm
    omega

/-- The large even subgraph lemma of Bermond, Jackson and Jaeger.
Every 3-edge cut meets the chosen even subgraph.

One route is the fractional T-join dominant, with T the odd-degree vertices
and capacity 1/3 on each edge. Every T-cut has odd size and therefore at least
three edges. A dominated convex combination of T-joins must use exactly one
edge of every 3-cut in each positive-weight term. One term has at most a third
of all edges by averaging, and its complement is the required even set. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBridgeless →
    ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧
      (∀ v, Even (A.filter (v ∈ ·)).card) ∧
      2 * G.edgeFinset.card ≤ 3 * A.card ∧
      ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
        (A.filter (crosses U)).Nonempty

/-- Jaeger's binary 4-flow theorem for finite loopless multigraphs with
no 1- or 3-edge cut. Distinct indices may have the same endpoints. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
    (∀ U : Finset V, let n := (Finset.univ.filter (fun e => crosses U (ends e))).card
      n ≠ 1 ∧ n ≠ 3) →
    ∃ D₁ D₂ : Finset E, (∀ v, Even (D₁.filter (fun e => v ∈ ends e)).card) ∧
      (∀ v, Even (D₂.filter (fun e => v ∈ ends e)).card) ∧
      ∀ e, e ∈ D₁ ∨ e ∈ D₂

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1.H2 := by
  intro large four V _ _ G _ hG
  classical
  obtain ⟨A, hA, pA, hlarge, hcut⟩ := large V G hG
  let F := G.edgeFinset
  let ends := duplicatedEnds F A
  have hdiag : ∀ e, ¬ (ends e).IsDiag := by
    rintro (e | e)
    · exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp e.property)
    · exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hA e.property))
  obtain ⟨D₁, D₂, p₁, p₂, hcover⟩ := four V (↥F ⊕ ↥A) ends hdiag
    (duplicated_cut_ne_one_or_three G hG A hA pA hcut)
  have parity (D : Finset (↥F ⊕ ↥A)) (h : ∀ v, Even (D.filter (fun e => v ∈ ends e)).card)
      (v : V) : Even ((forgetCopies D).filter (v ∈ ·)).card := by
    let p : Sym2 V → Prop := fun e => v ∈ e
    have h' := even_forgetCopies D p (by
      convert h v using 2
      exact @Finset.filter_congr_decidable _ _ _ _ _)
    have heq : @Finset.filter _ p (fun e => Classical.propDecidable (p e)) (forgetCopies D) =
        (forgetCopies D).filter (v ∈ ·) :=
      @Finset.filter_congr_decidable _ _ _ _ _
    exact heq ▸ h'
  refine cover_of_large_even_set G A (forgetCopies D₁) (forgetCopies D₂) hA
    (forgetCopies_subset hA D₁) (forgetCopies_subset hA D₂) pA (parity D₁ p₁) (parity D₂ p₂) ?_ hlarge
  intro e he
  by_cases eA : e ∈ A
  · exact Or.inl eA
  · exact Or.inr ((hcover (.inl ⟨e, he⟩)).imp
      (mem_forgetCopies D₁ he eA) (mem_forgetCopies D₂ he eA))

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1


-- Step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2.R1
-- Credit: @zepedroc
-- H1 := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsBridgeless → ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧ (∀ v, Even (A.filter (v ∈ ·)).card) ∧ 2 * G.edgeFinset.card ≤ 3 * A.card ∧ ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 → (A.filter (crosses U)).Nonempty
-- Cut lemmas adapted from reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2.R1 (walk-crossing argument credited there to @maha1).

/-!
# A large even subgraph intersecting all three-edge cuts

The graph-theoretic conclusion is the lemma in §3.2 of Bermond, Jackson and Jaeger,
*Shortest coverings of graphs with cycles* (1983), doi:10.1016/0095-8956(83)90056-4.

Replace each vertex of positive degree by a cycle on its edge incidences. The resulting
cubic multigraph has the constant fractional perfect matching `1/3`. Its odd-cut
inequalities follow from the cyclic order of the incidences and bridgelessness.
Edmonds' perfect matching polytope theorem gives a convex combination of perfect
matchings. Every matching with positive coefficient uses one edge from each tight
three-edge cut. One of these matchings selects at most a third of the original
edges. Their complement has even degrees.
-/

open Finset SimpleGraph
open scoped Classical Topology

namespace BJJH1

private def crosses {V : Type} [DecidableEq V] (U : Finset V) (e : Sym2 V) : Prop :=
  ¬ (e.map (fun v => decide (v ∈ U))).IsDiag

-- Adapted from @zepedroc's queued short-cycle-cover reduction R2.H2.R1.H1.R1.H2.R1.
private lemma crosses_mk {V : Type} [DecidableEq V] {U : Finset V} {u v : V} :
    crosses U s(u, v) ↔ (u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U) := by
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
    simp [crosses, Sym2.mk_isDiag_iff, hu, hv]

-- The queued reduction credits the Fan–Raspaud R3.H1 proof by maha1 for this argument.
private lemma walk_crossing_edge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {x y : V} (p : G.Walk x y) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ e ∈ p.edges, crosses U e := by
  induction p with
  | nil => exact absurd hx hy
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ U
    · obtain ⟨e, he, hc⟩ := ih hb hy
      exact ⟨e, List.mem_cons_of_mem _ he, hc⟩
    · exact ⟨s(a, b), List.mem_cons_self, crosses_mk.mpr (Or.inl ⟨hx, hb⟩)⟩

private lemma cut_card_ne_one {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBridgeless) (U : Finset V) :
    (G.edgeFinset.filter (crosses U)).card ≠ 1 := by
  intro hcard
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hit : e ∈ G.edgeFinset.filter (crosses U) := by rw [he]; simp
  have aux {a b : V} (h : s(a, b) = e) (ha : a ∈ U) (hb : b ∉ U) : False := by
    have hmem : s(a, b) ∈ G.edgeFinset := by rw [h]; exact (Finset.mem_filter.mp hit).1
    have hadj : G.Adj a b := mem_edgeFinset.mp hmem
    have hp := hG s(a, b) hadj
    rw [isBridge_iff_forall_walk_mem_edges] at hp
    push Not at hp
    obtain ⟨p, hp⟩ := hp
    obtain ⟨f, hf, hc⟩ := walk_crossing_edge p ha hb
    have hfc : f ∈ G.edgeFinset.filter (crosses U) :=
      Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (p.edges_subset_edgeSet hf), hc⟩
    rw [he, Finset.mem_singleton] at hfc
    exact hp ((hfc.trans h.symm) ▸ hf)
  induction e using Sym2.ind with
  | h a b =>
    rcases crosses_mk.mp (Finset.mem_filter.mp hit).2 with hab | hba
    · exact aux rfl hab.1 hab.2
    · exact aux Sym2.eq_swap hba.1 hba.2

section Fractional

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]

private def valid (g : E → V × V) (W : Finset V) (e : E) : Prop :=
  (g e).1 ∈ W ∧ (g e).2 ∈ W ∧ (g e).1 ≠ (g e).2

private def star (g : E → V × V) (v : V) : Finset E :=
  univ.filter (fun e => (g e).1 = v ∨ (g e).2 = v)

private def border (g : E → V × V) (U : Finset V) : Finset E :=
  univ.filter (fun e => ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U))

private def inside (g : E → V × V) (U : Finset V) : Finset E :=
  univ.filter (fun e => (g e).1 ∈ U ∧ (g e).2 ∈ U)

private def weight (S : Finset E) (x : E → ℝ) : ℝ := ∑ e ∈ S, x e

private noncomputable def indicator (M : Finset E) : E → ℝ := fun e => if e ∈ M then 1 else 0

private def Feasible (g : E → V × V) (W : Finset V) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ e, ¬ valid g W e → x e = 0) ∧
    (∀ v ∈ W, weight (star g v) x = 1) ∧
    (∀ U ⊆ W, Odd U.card → 1 ≤ weight (border g U) x)

private def Matching (g : E → V × V) (W : Finset V) (M : Finset E) : Prop :=
  (∀ e ∈ M, valid g W e) ∧ (∀ v ∈ W, (M ∩ star g v).card = 1)

omit [Fintype E] in
private lemma weight_indicator (S M : Finset E) :
    weight S (indicator M) = ((M ∩ S).card : ℝ) := by
  simp [weight, indicator, inter_comm]

omit [Fintype E] [DecidableEq E] in
private lemma weight_add (S : Finset E) (x y : E → ℝ) :
    weight S (x + y) = weight S x + weight S y := sum_add_distrib

omit [Fintype E] [DecidableEq E] in
private lemma weight_smul (S : Finset E) (a : ℝ) (x : E → ℝ) :
    weight S (a • x) = a * weight S x := (mul_sum ..).symm

omit [DecidableEq E] in
private lemma sum_stars (g : E → V × V) (U : Finset V) (x : E → ℝ)
    (hloop : ∀ e, (g e).1 = (g e).2 → x e = 0) :
    ∑ v ∈ U, weight (star g v) x = 2 * weight (inside g U) x + weight (border g U) x := by
  simp only [weight, star, border, inside, sum_filter, ← sum_add_distrib, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : (g e).1 = (g e).2
  · simp [hloop e h]
  have hp (v : V) : ((g e).1 = v ∨ (g e).2 = v) ↔ v ∈ ({(g e).1, (g e).2} : Finset V) := by
    simp only [mem_insert, mem_singleton]
    exact or_congr eq_comm eq_comm
  simp_rw [hp, ← sum_filter]
  change ((∑ _v ∈ U.filter (· ∈ ({(g e).1, (g e).2} : Finset V)), x e)) = _
  rw [show (U.filter (· ∈ ({(g e).1, (g e).2} : Finset V))) = U ∩ {(g e).1, (g e).2} by
    ext v
    simp]
  rw [sum_const, nsmul_eq_mul]
  by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U
  · have hh : ({(g e).1, (g e).2} : Finset V) ⊆ U := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ha
      · rwa [mem_singleton.mp hv]
    rw [inter_eq_right.mpr hh]
    simp [ha, hb, h]
  · rw [show U ∩ {(g e).1, (g e).2} = {(g e).1} by ext; simp; aesop]
    simp [ha, hb]
  · rw [show U ∩ {(g e).1, (g e).2} = {(g e).2} by ext; simp; aesop]
    simp [ha, hb]
  · rw [disjoint_iff_inter_eq_empty.mp (by simp [ha, hb])]
    simp [ha, hb]

private lemma matching_border (g : E → V × V) (W : Finset V) (M : Finset E)
    (hM : Matching g W M) (U : Finset V) (hU : U ⊆ W) :
    U.card % 2 = (M ∩ border g U).card % 2 := by
  have h := sum_stars g U (indicator M) (fun e he => by
    have hn : e ∉ M := fun hm => (hM.1 e hm).2.2 he
    simp [indicator, hn])
  have hs : ∑ v ∈ U, weight (star g v) (indicator M) = (U.card : ℝ) := by
    rw [show ∑ v ∈ U, weight (star g v) (indicator M) = ∑ _v ∈ U, (1 : ℝ) by
      apply sum_congr rfl
      intro v hv
      simp [weight_indicator, hM.2 v (hU hv)]]
    simp
  rw [hs, weight_indicator, weight_indicator] at h
  have hn : U.card = 2 * (M ∩ inside g U).card + (M ∩ border g U).card := by
    exact_mod_cast h
  omega

private lemma matching_feasible (g : E → V × V) (W : Finset V) (M : Finset E)
    (hM : Matching g W M) : Feasible g W (indicator M) := by
  refine ⟨fun e => by simp [indicator, apply_ite], fun e he => ?_, fun v hv => ?_,
    fun U hU hodd => ?_⟩
  · have hn : e ∉ M := fun hm => he (hM.1 e hm)
    simp [indicator, hn]
  · simp [weight_indicator, hM.2 v hv]
  · have h := matching_border g W M hM U hU
    rw [Nat.odd_iff] at hodd
    rw [weight_indicator]
    exact_mod_cast (show 1 ≤ (M ∩ border g U).card by omega)

private def matchingPoints (g : E → V × V) (W : Finset V) : Set (E → ℝ) :=
  {y | ∃ M, Matching g W M ∧ y = indicator M}

omit [Fintype E] [DecidableEq E] in
private lemma continuous_weight (S : Finset E) : Continuous (weight S) := by
  unfold weight
  fun_prop

omit [DecidableEq E] in
private lemma feasible_le_one (g : E → V × V) (W : Finset V) {x : E → ℝ}
    (hx : Feasible g W x) (e : E) : x e ≤ 1 := by
  by_cases hv : valid g W e
  · rw [← hx.2.2.1 _ hv.1]
    exact single_le_sum (fun f _ => hx.1 f) (by simp [star])
  · simp [hx.2.1 e hv]

omit [DecidableEq E] in
private lemma feasible_compact (g : E → V × V) (W : Finset V) :
    IsCompact {x | Feasible g W x} := by
  have hclosed : IsClosed {x | Feasible g W x} := by
    simpa only [Feasible, Set.ofPred_and, Set.ofPred_forall] using
      (isClosed_iInter fun e : E => isClosed_le continuous_const (continuous_apply e)).inter
        ((isClosed_iInter fun e : E => isClosed_iInter fun _ : ¬ valid g W e =>
          isClosed_eq (continuous_apply e) continuous_const).inter
          ((isClosed_iInter fun v : V => isClosed_iInter fun _ : v ∈ W =>
            isClosed_eq (continuous_weight (star g v)) continuous_const).inter
            (isClosed_iInter fun U : Finset V => isClosed_iInter fun _ : U ⊆ W =>
              isClosed_iInter fun _ : Odd U.card =>
                isClosed_le continuous_const (continuous_weight (border g U)))))
  exact (isCompact_Icc (α := E → ℝ)).of_isClosed_subset hclosed
    (fun _ hx => ⟨hx.1, feasible_le_one g W hx⟩)

omit [DecidableEq E] in
private lemma feasible_convex (g : E → V × V) (W : Finset V) :
    Convex ℝ {x | Feasible g W x} := by
  intro x hx y hy a b ha hb hab
  change Feasible g W x at hx
  change Feasible g W y at hy
  refine ⟨fun e => add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)),
    fun e he => ?_, fun v hv => ?_, fun U hU hodd => ?_⟩
  · change a * x e + b * y e = 0
    simp [hx.2.1 e he, hy.2.1 e he]
  · rw [weight_add, weight_smul, weight_smul, hx.2.2.1 v hv, hy.2.2.1 v hv]
    simpa using hab
  · rw [weight_add, weight_smul, weight_smul, ← hab]
    exact add_le_add (by simpa using mul_le_mul_of_nonneg_left (hx.2.2.2 U hU hodd) ha)
      (by simpa using mul_le_mul_of_nonneg_left (hy.2.2.2 U hU hodd) hb)

omit [DecidableEq E] in
private lemma border_compl_weight (g : E → V × V) (W U : Finset V) (x : E → ℝ)
    (hzero : ∀ e, ¬ valid g W e → x e = 0) :
    weight (border g (W \ U)) x = weight (border g U) x := by
  unfold weight border
  simp only [sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : valid g W e
  · by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U <;>
      simp [ha, hb, h.1, h.2.1]
  · simp [hzero e h]

omit [DecidableEq E] in
private lemma border_singleton_weight (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hzero : ∀ e, ¬ valid g W e → x e = 0) (v : V) :
    weight (border g {v}) x = weight (star g v) x := by
  unfold weight border star
  simp only [sum_filter, mem_singleton]
  apply sum_congr rfl
  intro e _
  by_cases h : valid g W e
  · by_cases ha : (g e).1 = v <;> by_cases hb : (g e).2 = v
    · exact (h.2.2 (ha.trans hb.symm)).elim
    all_goals simp [ha, hb]
  · simp [hzero e h]

private lemma exists_matching_of_feasible (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hx : Feasible g W x) :
    ∃ M, Matching g W M ∧ ∀ e ∈ M, 0 < x e := by
  let H : SimpleGraph W :=
    { Adj := fun a b => ∃ e, 0 < x e ∧ s((g e).1, (g e).2) = s(a.val, b.val)
      symm := ⟨fun _ _ ⟨e, he, hab⟩ => ⟨e, he, hab.trans Sym2.eq_swap⟩⟩
      loopless := ⟨by
        rintro a ⟨e, he, haa⟩
        have hv : valid g W e := by
          by_contra hn
          exact he.ne' (hx.2.1 e hn)
        apply hv.2.2
        apply Sym2.mk_isDiag_iff.mp
        rw [haa]
        exact Sym2.mk_isDiag_iff.mpr rfl⟩ }
  have hv (e : E) (he : 0 < x e) : valid g W e := by
    by_contra hn
    exact he.ne' (hx.2.1 e hn)
  have hmatch : ∃ K : H.Subgraph, K.IsPerfectMatching := by
    rw [tutte]
    intro S
    let D := (⊤ : H.Subgraph).deleteVerts S
    let incl : D.verts ↪ V := Function.Embedding.subtype _ |>.trans (Function.Embedding.subtype _)
    let T := S.toFinset.map (Function.Embedding.subtype (· ∈ W))
    let Q (c : D.coe.oddComponents) := c.val.supp.toFinset.map incl
    have hT : T ⊆ W := by
      intro v h
      obtain ⟨a, _, rfl⟩ := mem_map.mp h
      exact a.property
    have hQ (c : D.coe.oddComponents) : Q c ⊆ W := by
      intro v h
      obtain ⟨a, _, rfl⟩ := mem_map.mp h
      exact a.val.property
    have hQodd (c : D.coe.oddComponents) : Odd (Q c).card := by
      rw [show (Q c).card = c.val.supp.ncard by
        exact (card_map incl).trans (Set.ncard_eq_toFinset_card' _).symm]
      exact c.property
    have hmem {a : W} : a.val ∈ T ↔ a ∈ S := by
      change (Function.Embedding.subtype (· ∈ W)) a ∈
        S.toFinset.map (Function.Embedding.subtype (· ∈ W)) ↔ a ∈ S
      simp only [mem_map, Set.mem_toFinset]
      exact ⟨fun ⟨b, hb, hba⟩ => (Subtype.val_injective hba) ▸ hb, fun h => ⟨a, h, rfl⟩⟩
    have hin {c : D.coe.oddComponents} {a : D.verts} : a.val.val ∈ Q c ↔ a ∈ c.val.supp := by
      change incl a ∈ Q c ↔ _
      simp [Q]
    have hnot {c : D.coe.oddComponents} {a : W} (ha : a.val ∈ Q c) : a ∉ S := by
      obtain ⟨b, hb, heq⟩ := mem_map.mp ha
      have hba : b.val = a := Subtype.ext heq
      have hb' : b.val ∈ (⊤ : H.Subgraph).verts \ S := b.property
      exact hba ▸ hb'.2
    have hstay {c : D.coe.oddComponents} {a b : W} (ha : a.val ∈ Q c)
        (hb : b ∉ S) (hab : H.Adj a b) : b.val ∈ Q c := by
      let a' : D.verts := ⟨a, by simpa [D, Subgraph.deleteVerts_verts] using hnot ha⟩
      let b' : D.verts := ⟨b, by simpa [D, Subgraph.deleteVerts_verts] using hb⟩
      have ha' : a' ∈ c.val.supp := hin.mp ha
      have hab' : D.coe.Adj a' b' := by
        change D.Adj a b
        simp [D, hnot ha, hb, hab]
      apply (hin (a := b')).mpr
      exact c.val.mem_supp_congr_adj hab' |>.mp ha'
    have hQdisj {c d : D.coe.oddComponents} (hcd : c ≠ d) {v : V} (hc : v ∈ Q c)
        (hd : v ∈ Q d) : False := by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hc
      have hc' : a ∈ c.val.supp := Set.mem_toFinset.mp ha
      have hd' : a ∈ d.val.supp := hin.mp hd
      exact hcd (Subtype.ext (hc'.symm.trans hd'))
    let B (c : D.coe.oddComponents) := (border g (Q c)).filter (fun e => 0 < x e)
    have hB (c : D.coe.oddComponents) (e : E) (he : e ∈ B c) :
        e ∈ border g T ∧ (if (g e).1 ∈ T then (g e).2 ∈ Q c else (g e).1 ∈ Q c) := by
      obtain ⟨hcut, hp⟩ := mem_filter.mp he
      let a : W := ⟨(g e).1, (hv e hp).1⟩
      let b : W := ⟨(g e).2, (hv e hp).2.1⟩
      have hab : H.Adj a b := ⟨e, hp, rfl⟩
      have hcut' : ¬ (a.val ∈ Q c ↔ b.val ∈ Q c) := (mem_filter.mp hcut).2
      by_cases ha : a.val ∈ Q c
      · have hb : b.val ∉ Q c := fun hb => hcut' (iff_of_true ha hb)
        have haT : a.val ∉ T := fun ht => hnot ha (hmem.mp ht)
        have hbT : b.val ∈ T := hmem.mpr (by
          by_contra hn
          exact hb (hstay ha hn hab))
        have hz : e ∈ border g T := by
          exact mem_filter.mpr ⟨mem_univ _, fun h => haT (h.mpr hbT)⟩
        exact ⟨hz, if_neg haT ▸ ha⟩
      · have hb : b.val ∈ Q c := by by_contra hn; exact hcut' (iff_of_false ha hn)
        have hbT : b.val ∉ T := fun ht => hnot hb (hmem.mp ht)
        have haT : a.val ∈ T := hmem.mpr (by
          by_contra hn
          exact ha (hstay hb hn hab.symm))
        have hz : e ∈ border g T := by
          exact mem_filter.mpr ⟨mem_univ _, fun h => hbT (h.mp haT)⟩
        exact ⟨hz, if_pos haT ▸ hb⟩
    have hd : (↑(univ : Finset D.coe.oddComponents) : Set D.coe.oddComponents).PairwiseDisjoint B := by
      intro c _ d _ hcd
      apply Finset.disjoint_left.mpr
      intro e hc hd
      have hc' := (hB c e hc).2
      have hd' := (hB d e hd).2
      by_cases ht : (g e).1 ∈ T <;> simp only [ht, if_true, if_false] at hc' hd'
      · exact hQdisj hcd hc' hd'
      · exact hQdisj hcd hc' hd'
    have hweight (c : D.coe.oddComponents) : weight (B c) x = weight (border g (Q c)) x := by
      unfold weight
      rw [sum_filter]
      apply sum_congr rfl
      intro e _
      by_cases he : 0 < x e
      · simp [he]
      · simp [le_antisymm (le_of_not_gt he) (hx.1 e)]
    have hbound : (Fintype.card D.coe.oddComponents : ℝ) ≤ T.card := by
      calc
        (Fintype.card D.coe.oddComponents : ℝ) = ∑ _c : D.coe.oddComponents, (1 : ℝ) := by simp
        _ ≤ ∑ c, weight (B c) x := sum_le_sum fun c _ => by
          rw [hweight]
          exact hx.2.2.2 (Q c) (hQ c) (hQodd c)
        _ = weight (univ.disjiUnion B hd) x := by unfold weight; rw [sum_disjiUnion]
        _ ≤ weight (border g T) x := sum_le_sum_of_subset_of_nonneg
          (fun e he => by obtain ⟨c, _, hc⟩ := mem_disjiUnion.mp he; exact (hB c e hc).1)
          (fun e _ _ => hx.1 e)
        _ ≤ ∑ v ∈ T, weight (star g v) x := by
          rw [sum_stars g T x (fun e he => hx.2.1 e (fun h => h.2.2 he))]
          have hnon := sum_nonneg (s := inside g T) (fun e _ => hx.1 e)
          change 0 ≤ weight (inside g T) x at hnon
          linarith
        _ = T.card := by
          calc
            _ = ∑ _v ∈ T, (1 : ℝ) := sum_congr rfl (fun v hvT => hx.2.2.1 v (hT hvT))
            _ = _ := by simp
    intro hbad
    apply (not_lt_of_ge (show D.coe.oddComponents.ncard ≤ S.ncard by
      have hh : Fintype.card D.coe.oddComponents ≤ T.card := by exact_mod_cast hbound
      simpa [T, Set.ncard_eq_toFinset_card', Set.toFinset_card] using hh)) hbad
  obtain ⟨K, hK⟩ := hmatch
  let K' := K.spanningCoe
  have hrep (a : K'.edgeFinset) :
      ∃ e, 0 < x e ∧ s((g e).1, (g e).2) = a.val.map Subtype.val := by
    obtain ⟨p, q, hpq⟩ := Sym2.exists.mp (show ∃ a₀ : Sym2 W, a.val = a₀ from ⟨a.val, rfl⟩)
    have hh : K'.Adj p q := mem_edgeFinset.mp (hpq ▸ a.property)
    obtain ⟨e, he, heq⟩ := K.adj_sub hh
    exact ⟨e, he, heq.trans (congrArg (Sym2.map Subtype.val) hpq).symm⟩
  choose f hfpos hfeq using hrep
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    rw [← hfeq a, ← hfeq b, hab]
  let fi : K'.edgeFinset ↪ E := ⟨f, hfinj⟩
  let M := univ.map fi
  have hMpos (e : E) (he : e ∈ M) : 0 < x e := by
    obtain ⟨a, _, rfl⟩ := mem_map.mp he
    exact hfpos a
  refine ⟨M, ⟨fun e he => hv e (hMpos e he), ?_⟩, hMpos⟩
  intro v hvW
  let a : W := ⟨v, hvW⟩
  have hinc (p : K'.edgeFinset) : fi p ∈ star g v ↔ a ∈ p.val := by
    have hh : fi p ∈ star g v ↔ (g (f p)).1 = v ∨ (g (f p)).2 = v := mem_filter_univ _
    rw [hh, or_congr eq_comm eq_comm, ← Sym2.mem_iff, hfeq, Sym2.mem_map]
    exact ⟨fun ⟨b, hb, hba⟩ => (Subtype.val_injective hba : b = a) ▸ hb,
      fun h => ⟨a, h, rfl⟩⟩
  have hm : M ∩ star g v = (univ.filter (fun p : K'.edgeFinset => a ∈ p.val)).map fi := by
    ext e
    simp only [M, mem_inter, mem_map, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, (hinc p).mp hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, (hinc p).mpr hp⟩
  rw [hm, card_map]
  have hcard : (univ.filter (fun p : K'.edgeFinset => a ∈ p.val)).card =
      (K'.incidenceFinset a).card := by
    rw [← Fintype.card_coe (univ.filter (fun p : K'.edgeFinset => a ∈ p.val)),
      ← Fintype.card_coe (K'.incidenceFinset a)]
    apply Fintype.card_congr
    rw [incidenceFinset_eq_filter]
    exact ⟨fun p => ⟨p.val.val, mem_filter.mpr ⟨p.val.property, (mem_filter.mp p.property).2⟩⟩,
      fun p => ⟨⟨p.val, (mem_filter.mp p.property).1⟩, mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp p.property).2⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [hcard, card_incidenceFinset_eq_degree]
  exact degree_eq_one_iff_existsUnique_adj.mpr ((Subgraph.isPerfectMatching_iff.mp hK) a)

private def shrink (U : Finset V) (r : V) (v : V) : V := if v ∈ U then v else r

private lemma tight_cut_contraction (g : E → V × V) (W U : Finset V) (r : V) (x : E → ℝ)
    (hx : Feasible g W x) (hU : U ⊆ W) (hr : r ∈ W \ U)
    (hodd : Odd (W \ U).card) (htight : weight (border g U) x = 1) :
    let g' := fun e => (shrink U r (g e).1, shrink U r (g e).2)
    let x' := fun e => if e ∈ inside g (W \ U) then 0 else x e
    Feasible g' (insert r U) x' := by
  intro g' x'
  have hrU : r ∉ U := (mem_sdiff.mp hr).2
  have hnon (e : E) : 0 ≤ x' e := by
    change 0 ≤ ite _ 0 (x e)
    split <;> first | exact le_rfl | exact hx.1 e
  have hz (e : E) (he : ¬ valid g' (insert r U) e) : x' e = 0 := by
    by_cases hv : valid g W e
    · have hcases : (g e).1 ∉ U ∧ (g e).2 ∉ U := by
        by_contra hn
        apply he
        unfold valid
        dsimp [g', shrink]
        by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U
        · simp [ha, hb, hv.2.2]
        · simp [ha, hb, (show (g e).1 ≠ r from fun h => hrU (h ▸ ha))]
        · simp [ha, hb, (show r ≠ (g e).2 from fun h => hrU (h.symm ▸ hb))]
        · exact (hn ⟨ha, hb⟩).elim
      simp [x', inside, hv.1, hv.2.1, hcases.1, hcases.2]
    · simp [x', hx.2.1 e hv]
  let pre := fun Q : Finset V => if r ∈ Q then Q.erase r ∪ (W \ U) else Q
  have hp (Q : Finset V) (hQ : Q ⊆ insert r U) :
      ∀ v ∈ W, v ∈ pre Q ↔ shrink U r v ∈ Q := by
    intro v hv
    by_cases h : r ∈ Q <;> by_cases hvU : v ∈ U
    · have hvr : v ≠ r := fun hv' => hrU (hv' ▸ hvU)
      simp [pre, shrink, h, hvU, hvr]
    · simp [pre, shrink, h, hvU, hv]
    · simp [pre, shrink, h, hvU]
    · have hnv : v ∉ Q := fun hvQ => by
        rcases mem_insert.mp (hQ hvQ) with rfl | hv'
        · exact h hvQ
        · exact hvU hv'
      simp [pre, shrink, h, hvU, hnv]
  have hborder (Q : Finset V) (hQ : Q ⊆ insert r U) :
      weight (border g' Q) x' = weight (border g (pre Q)) x := by
    simp only [weight, border, sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases hv : valid g W e
    · have ha := hp Q hQ _ hv.1
      have hb := hp Q hQ _ hv.2.1
      change (if ¬ (shrink U r (g e).1 ∈ Q ↔ shrink U r (g e).2 ∈ Q) then x' e else 0)
        = if ¬ ((g e).1 ∈ pre Q ↔ (g e).2 ∈ pre Q) then x e else 0
      by_cases hi : e ∈ inside g (W \ U)
      · have hh := mem_filter.mp hi
        have h₁ := (mem_sdiff.mp hh.2.1).2
        have h₂ := (mem_sdiff.mp hh.2.2).2
        simp [ha, hb, shrink, h₁, h₂]
      · simp [ha, hb, x', hi]
    · simp [x', hx.2.1 e hv]
  refine ⟨hnon, hz, ?_, ?_⟩
  · intro v hv
    rw [← border_singleton_weight g' (insert r U) x' hz v,
      hborder {v} (singleton_subset_iff.mpr hv)]
    rcases mem_insert.mp hv with rfl | hvU
    · have hpre : pre {v} = W \ U := by simp [pre]
      rw [hpre, border_compl_weight g W U x hx.2.1, htight]
    · have hvne : r ≠ v := fun h => hrU (h.symm ▸ hvU)
      rw [show pre {v} = {v} by simp [pre, hvne], border_singleton_weight g W x hx.2.1]
      exact hx.2.2.1 v (hU hvU)
  · intro Q hQ ho
    rw [hborder Q hQ]
    have hQU : Q.erase r ⊆ U := by
      intro v hv
      exact (mem_insert.mp (hQ (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
    by_cases hrQ : r ∈ Q
    · rw [show pre Q = Q.erase r ∪ (W \ U) by simp [pre, hrQ]]
      apply hx.2.2.2 _ (union_subset (hQU.trans hU) sdiff_subset)
      rw [card_union_of_disjoint (disjoint_left.mpr fun v hv₁ hv₂ =>
        (mem_sdiff.mp hv₂).2 (hQU hv₁)), card_erase_of_mem hrQ, Nat.odd_iff]
      rw [Nat.odd_iff] at ho hodd
      have hpos := card_pos.mpr ⟨r, hrQ⟩
      omega
    · have hQU' : Q ⊆ U := erase_eq_of_notMem hrQ ▸ hQU
      simpa [pre, hrQ] using hx.2.2.2 Q (hQU'.trans hU) ho

private lemma positive_matching_combination (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hx : x ∈ convexHull ℝ (matchingPoints g W)) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (M : ι → Finset E),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, Matching g W (M i)) ∧
      ∀ e, (∑ i, w i * indicator (M i) e) = x e := by
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hz' (i : ι) : ∃ M, Matching g W M ∧ z i = indicator M := hz i
  choose M hM hzi using hz'
  let S := (univ : Finset ι).filter (fun i => 0 < w i)
  have hz₀ (i : ι) (hi : ¬ 0 < w i) : w i = 0 := le_antisymm (le_of_not_gt hi) (hw₀ i)
  refine ⟨S, inferInstance, fun i => w i.val, fun i => M i.val,
    fun i => (mem_filter.mp i.property).2, ?_, fun i => hM i.val, fun e => ?_⟩
  · rw [sum_coe_sort, show ∑ i ∈ S, w i = ∑ i, w i by
      simp only [S, sum_filter]; apply sum_congr rfl
      intro i _; by_cases hi : 0 < w i <;> simp [hi, hz₀ i], hw₁]
  · change (∑ i : S, (fun j => w j * indicator (M j) e) i.val) = x e
    rw [sum_coe_sort (s := S) (f := fun i => w i * indicator (M i) e),
      show ∑ i ∈ S, w i * indicator (M i) e = ∑ i, w i * indicator (M i) e by
      simp only [S, sum_filter]; apply sum_congr rfl
      intro i _; by_cases hi : 0 < w i <;> simp [hi, hz₀ i]]
    have h := congrFun hsum e
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzi] using h

private lemma contracted_matching_edge (g : E → V × V) (W U : Finset V) (r : V) (M : Finset E)
    (hr : r ∈ W \ U)
    (hM : Matching (fun e => (shrink U r (g e).1, shrink U r (g e).2)) (insert r U) M)
    (hvalid : ∀ e ∈ M, valid g W e) :
    (∀ e ∈ M, e ∉ inside g (W \ U)) ∧
    (∃ e, M ∩ border g U = {e}) ∧
    (∀ v ∈ U, (M ∩ star g v).card = 1) := by
  have hno (e : E) (he : e ∈ M) : e ∉ inside g (W \ U) := by
    intro hi
    have h := (mem_filter.mp hi).2
    have hne := (hM.1 e he).2.2
    exact hne (by simp [shrink, (mem_sdiff.mp h.1).2, (mem_sdiff.mp h.2).2])
  let g' := fun e => (shrink U r (g e).1, shrink U r (g e).2)
  have hrU : r ∉ U := (mem_sdiff.mp hr).2
  have hrEq : M ∩ star g' r = M ∩ border g U := by
    ext e
    simp only [mem_inter, star, border, mem_filter, mem_univ, true_and, g', shrink]
    by_cases hm : e ∈ M
    · have he := hvalid e hm
      have h := hno e hm
      by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U
      · have ha' : (g e).1 ≠ r := fun t => hrU (t ▸ ha)
        have hb' : (g e).2 ≠ r := fun t => hrU (t ▸ hb)
        simp [hm, ha, hb, ha', hb']
      · simp [hm, ha, hb]
      · simp [hm, ha, hb]
      · exact (h (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨he.1, ha⟩,
          mem_sdiff.mpr ⟨he.2.1, hb⟩⟩)).elim
    · simp [hm]
  refine ⟨hno, card_eq_one.mp (hrEq ▸ hM.2 r (mem_insert_self _ _)), fun v hv => ?_⟩
  have hvne : r ≠ v := fun h => hrU (h.symm ▸ hv)
  have hs : star g' v = star g v := by
    ext e
    have h₁ : e ∈ star g' v ↔ (g' e).1 = v ∨ (g' e).2 = v := mem_filter_univ _
    have h₂ : e ∈ star g v ↔ (g e).1 = v ∨ (g e).2 = v := mem_filter_univ _
    rw [h₁, h₂]
    dsimp [g', shrink]
    by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U <;>
      simp [ha, hb, hvne] <;> aesop
  exact hs ▸ hM.2 v (mem_insert_of_mem hv)

private lemma glue_matchings (g : E → V × V) (W U : Finset V) (L R : Finset E)
    (hL : ∀ e ∈ L, valid g W e) (hR : ∀ e ∈ R, valid g W e)
    (hl : ∀ e ∈ L, e ∉ inside g (W \ U)) (hr : ∀ e ∈ R, e ∉ inside g U)
    (hcut : L ∩ border g U = R ∩ border g U)
    (hDl : ∀ v ∈ U, (L ∩ star g v).card = 1)
    (hDr : ∀ v ∈ W \ U, (R ∩ star g v).card = 1) :
    Matching g W (L ∪ R) := by
  refine ⟨fun e he => (mem_union.mp he).elim (hL e) (hR e), fun v hv => ?_⟩
  by_cases hvU : v ∈ U
  · suffices hh : (L ∪ R) ∩ star g v = L ∩ star g v by rw [hh]; exact hDl v hvU
    ext e
    simp only [mem_inter, mem_union]
    refine ⟨fun ⟨he, hs⟩ => ⟨he.elim id (fun heR => ?_), hs⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩
    have hB : e ∈ border g U := by
      have hs' := (mem_filter.mp hs).2
      have hh := hr e heR
      simp only [border, mem_filter, mem_univ, true_and]
      simp only [inside, mem_filter, mem_univ, true_and] at hh
      rcases hs' with ha | hb
      · exact fun h => hh ⟨ha.symm ▸ hvU, h.mp (ha.symm ▸ hvU)⟩
      · exact fun h => hh ⟨h.mpr (hb.symm ▸ hvU), hb.symm ▸ hvU⟩
    exact (mem_inter.mp (hcut.symm ▸ mem_inter.mpr ⟨heR, hB⟩)).1
  · suffices hh : (L ∪ R) ∩ star g v = R ∩ star g v by
      rw [hh]; exact hDr v (mem_sdiff.mpr ⟨hv, hvU⟩)
    ext e
    simp only [mem_inter, mem_union]
    refine ⟨fun ⟨he, hs⟩ => ⟨he.elim (fun heL => ?_) id, hs⟩, fun h => ⟨Or.inr h.1, h.2⟩⟩
    have hh := hl e heL
    have hval := hL e heL
    have hB : e ∈ border g U := by
      simp only [border, mem_filter, mem_univ, true_and]
      simp only [inside, mem_filter, mem_univ, true_and, mem_sdiff] at hh
      rcases (mem_filter.mp hs).2 with ha | hb
      · have hnot : (g e).1 ∉ U := ha.symm ▸ hvU
        exact fun h => hh ⟨⟨hval.1, hnot⟩, hval.2.1, fun ht => hnot (h.mpr ht)⟩
      · have hnot : (g e).2 ∉ U := hb.symm ▸ hvU
        exact fun h => hh ⟨⟨hval.1, fun ht => hnot (h.mp ht)⟩, hval.2.1, hnot⟩
    exact (mem_inter.mp (hcut ▸ mem_inter.mpr ⟨heL, hB⟩)).1

-- Couple the two distributions by their common marginal on the unique cut edge.
private lemma tight_cut_glue (g : E → V × V) (W U : Finset V) (l r : V) (x : E → ℝ)
    (hx : Feasible g W x) (hU : U ⊆ W) (hl : l ∈ U) (hr : r ∈ W \ U)
    (hleft : (fun e => if e ∈ inside g (W \ U) then 0 else x e) ∈
      convexHull ℝ (matchingPoints (fun e => (shrink U r (g e).1, shrink U r (g e).2))
        (insert r U)))
    (hright : (fun e => if e ∈ inside g U then 0 else x e) ∈
      convexHull ℝ (matchingPoints
        (fun e => (shrink (W \ U) l (g e).1, shrink (W \ U) l (g e).2))
        (insert l (W \ U)))) :
    x ∈ convexHull ℝ (matchingPoints g W) := by
  obtain ⟨ι, _, p, L, hp, hp₁, hL, hLE⟩ := positive_matching_combination _ _ _ hleft
  obtain ⟨κ, _, q, R, hq, hq₁, hR, hRE⟩ := positive_matching_combination _ _ _ hright
  have hlpos (i : ι) (e : E) (he : e ∈ L i) : 0 < x e := by
    have h := single_le_sum (s := (univ : Finset ι))
      (f := fun j => p j * indicator (L j) e)
      (fun j _ => mul_nonneg (hp j).le (by simp [indicator, apply_ite])) (mem_univ i)
    rw [hLE, show indicator (L i) e = 1 by simp [indicator, he], mul_one] at h
    split at h
    · exact (not_lt_of_ge h (hp i)).elim
    · exact (hp i).trans_le h
  have hrpos (j : κ) (e : E) (he : e ∈ R j) : 0 < x e := by
    have h := single_le_sum (s := (univ : Finset κ))
      (f := fun k => q k * indicator (R k) e)
      (fun k _ => mul_nonneg (hq k).le (by simp [indicator, apply_ite])) (mem_univ j)
    rw [hRE, show indicator (R j) e = 1 by simp [indicator, he], mul_one] at h
    split at h
    · exact (not_lt_of_ge h (hq j)).elim
    · exact (hq j).trans_le h
  have hv (e : E) (h : 0 < x e) : valid g W e := by
    by_contra hn
    exact h.ne' (hx.2.1 e hn)
  have hvL (i : ι) (e : E) (he : e ∈ L i) := hv e (hlpos i e he)
  have hvR (j : κ) (e : E) (he : e ∈ R j) := hv e (hrpos j e he)
  have hcomp : W \ (W \ U) = U := by ext v; simp; aesop
  have hLc (i : ι) := contracted_matching_edge g W U r (L i) hr (hL i) (hvL i)
  have hRc (j : κ) := contracted_matching_edge g W (W \ U) l (R j) (hcomp.symm ▸ hl)
    (hR j) (hvR j)
  have hRcut (j : κ) : R j ∩ border g (W \ U) = R j ∩ border g U := by
    ext e
    simp only [mem_inter, border, mem_filter, mem_univ, true_and]
    by_cases he : e ∈ R j
    · have h := hvR j e he
      by_cases ha : (g e).1 ∈ U <;> by_cases hb : (g e).2 ∈ U <;>
        simp [he, h.1, h.2.1, ha, hb]
    · simp [he]
  choose a ha using fun i => (hLc i).2.1
  choose b hb using fun j => (hRcut j).symm ▸ (hRc j).2.1
  have hamem (i : ι) : a i ∈ L i ∩ border g U := by rw [ha]; simp
  have hbmem (j : κ) : b j ∈ R j ∩ border g U := by rw [hb]; simp
  have ha_pos (i : ι) : 0 < x (a i) := hlpos i _ (mem_inter.mp (hamem i)).1
  have hb_pos (j : κ) : 0 < x (b j) := hrpos j _ (mem_inter.mp (hbmem j)).1
  have hnotin (e : E) (he : e ∈ border g U) :
      e ∉ inside g U ∧ e ∉ inside g (W \ U) := by
    have he' := (mem_filter.mp he).2
    constructor <;> intro hi
    · have hh := (mem_filter.mp hi).2
      exact he' (iff_of_true hh.1 hh.2)
    · have hh := (mem_filter.mp hi).2
      exact he' (iff_of_false (mem_sdiff.mp hh.1).2 (mem_sdiff.mp hh.2).2)
  have hma (e : E) (he : e ∈ border g U) : (∑ i, if a i = e then p i else 0) = x e := by
    calc
      _ = ∑ i, p i * indicator (L i) e := by
        apply sum_congr rfl
        intro i _
        have hm : e ∈ L i ↔ a i = e := by
          rw [show (a i = e) ↔ e = a i from eq_comm, ← mem_singleton, ← ha, mem_inter]
          exact ⟨fun h => ⟨h, he⟩, And.left⟩
        simp [indicator, hm, mul_ite]
      _ = x e := by rw [hLE, if_neg (hnotin e he).2]
  have hmb (e : E) (he : e ∈ border g U) : (∑ j, if b j = e then q j else 0) = x e := by
    calc
      _ = ∑ j, q j * indicator (R j) e := by
        apply sum_congr rfl
        intro j _
        have hm : e ∈ R j ↔ b j = e := by
          rw [show (b j = e) ↔ e = b j from eq_comm, ← mem_singleton, ← hb, mem_inter]
          exact ⟨fun h => ⟨h, he⟩, And.left⟩
        simp [indicator, hm, mul_ite]
      _ = x e := by rw [hRE, if_neg (hnotin e he).1]
  let w (i : ι) (j : κ) := if a i = b j then p i * q j / x (a i) else 0
  have hrow (i : ι) : (∑ j, w i j) = p i := by
    calc
      _ = p i / x (a i) * ∑ j, if b j = a i then q j else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        by_cases h : a i = b j <;> simp [w, h, eq_comm, mul_div_right_comm]
      _ = p i := by rw [hmb _ (mem_inter.mp (hamem i)).2]; field_simp [(ha_pos i).ne']
  have hcol (j : κ) : (∑ i, w i j) = q j := by
    calc
      _ = q j / x (b j) * ∑ i, if a i = b j then p i else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        by_cases h : a i = b j
        · simp [w, h, mul_div_right_comm]
          ring
        · simp [w, h]
      _ = q j := by rw [hma _ (mem_inter.mp (hbmem j)).2]; field_simp [(hb_pos j).ne']
  have hsum : (∑ i, ∑ j, w i j) = 1 := by simp [hrow, hp₁]
  have hex : ∃ i j, a i = b j := by
    by_contra hn
    push Not at hn
    simp [w, hn] at hsum
  obtain ⟨i₀, j₀, h₀⟩ := hex
  have hglue {i j} (h : a i = b j) : Matching g W (L i ∪ R j) :=
    glue_matchings g W U (L i) (R j) (hvL i) (hvR j) (hLc i).1
      (fun e he => hcomp ▸ (hRc j).1 e he) (by rw [ha, hb, h]) (hLc i).2.2 (hRc j).2.2
  let M (ij : ι × κ) :=
    if a ij.1 = b ij.2 then L ij.1 ∪ R ij.2 else L i₀ ∪ R j₀
  refine mem_convexHull_of_exists_fintype (fun ij : ι × κ => w ij.1 ij.2)
    (fun ij => indicator (M ij)) ?_ ?_ ?_ ?_
  · intro ij
    by_cases h : a ij.1 = b ij.2 <;> simp [w, h]
    exact div_nonneg (mul_nonneg (hp _).le (hq _).le) (hb_pos _).le
  · simpa only [Fintype.sum_prod_type] using hsum
  · intro ij
    refine ⟨M ij, ?_, rfl⟩
    by_cases h : a ij.1 = b ij.2
    · simpa [M, h] using hglue h
    · simpa [M, h] using hglue h₀
  · ext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    by_cases he : e ∈ inside g (W \ U)
    · calc
        _ = ∑ i, ∑ j, w i j * indicator (R j) e := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          by_cases h : a i = b j
          · have hn : e ∉ L i := fun hmem => (hLc i).1 e hmem he
            simp [M, h, indicator, hn]
          · simp [w, h]
        _ = ∑ j, q j * indicator (R j) e := by
          rw [sum_comm]
          simp only [← sum_mul, hcol]
        _ = x e := by
          rw [hRE, if_neg]
          intro hi
          exact (mem_sdiff.mp (mem_filter.mp he).2.1).2 (mem_filter.mp hi).2.1
    · calc
        _ = ∑ i, ∑ j, w i j * indicator (L i) e := by
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          by_cases h : a i = b j
          · have himp (hm : e ∈ R j) : e ∈ L i := by
              have hv' := hvR j e hm
              have hout : e ∉ inside g U := hcomp ▸ (hRc j).1 e hm
              have hB : e ∈ border g U := by
                simp only [border, mem_filter, mem_univ, true_and]
                intro heq
                by_cases he₁ : (g e).1 ∈ U
                · exact hout (mem_filter.mpr ⟨mem_univ _, he₁, heq.mp he₁⟩)
                · exact he (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hv'.1, he₁⟩,
                    mem_sdiff.mpr ⟨hv'.2.1, fun h₂ => he₁ (heq.mpr h₂)⟩⟩)
              have heq : L i ∩ border g U = R j ∩ border g U := by rw [ha, hb, h]
              exact (mem_inter.mp (heq.symm ▸ mem_inter.mpr ⟨hm, hB⟩)).1
            simp [M, h, indicator, or_iff_left_of_imp himp]
          · simp [w, h]
        _ = _ := by simp only [← sum_mul, hrow, hLE, if_neg he]

omit [DecidableEq E] in
private lemma feasible_even (g : E → V × V) (W : Finset V) {x : E → ℝ}
    (hx : Feasible g W x) : Even W.card := by
  by_contra hn
  have ho := hx.2.2.2 W Subset.rfl (Nat.not_even_iff_odd.mp hn)
  have hz : weight (border g W) x = 0 := by
    unfold weight
    apply sum_eq_zero
    intro e he
    apply hx.2.1 e
    intro hv
    exact (mem_filter.mp he).2 (iff_of_true hv.1 hv.2.1)
  linarith

private lemma odd_compl {W U : Finset V} (hU : U ⊆ W) (hW : Even W.card)
    (ho : Odd U.card) : Odd (W \ U).card := by
  rw [card_sdiff_of_subset hU, Nat.odd_iff]
  have hle := card_le_card hU
  rw [Nat.even_iff] at hW
  rw [Nat.odd_iff] at ho
  omega

-- When all nontrivial odd cuts are slack, extend the segment from a supported matching
-- through the fractional point. Extremality forces the two points to coincide.
private lemma extreme_of_slack [Fintype V] (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hx : x ∈ ({x | Feasible g W x} : Set (E → ℝ)).extremePoints ℝ)
    (hslack : ∀ U ⊆ W, Odd U.card → 1 < U.card → 1 < (W \ U).card →
      1 < weight (border g U) x) :
    x ∈ matchingPoints g W := by
  rw [mem_extremePoints_iff_left] at hx
  have hx' : Feasible g W x := hx.1
  obtain ⟨M, hM, hpos⟩ := exists_matching_of_feasible g W x hx'
  let m := indicator M
  have hm : Feasible g W m := matching_feasible g W M hM
  let z : ℝ → E → ℝ := fun t => (1 + t) • x + (-t) • m
  have hz0 : z 0 = x := by simp [z]
  have hcont : Continuous z := by unfold z; fun_prop
  have hzero (t : ℝ) (e : E) (he : ¬ valid g W e) : z t e = 0 := by
    change (1 + t) * x e + (-t) * m e = 0
    simp [hx'.2.1 e he, hm.2.1 e he]
  have hdeg (t : ℝ) (v : V) (hv : v ∈ W) : weight (star g v) (z t) = 1 := by
    simp only [z, weight_add, weight_smul, hx'.2.2.1 v hv, hm.2.2.1 v hv]
    ring
  have hcoord : ∀ᶠ t : ℝ in 𝓝 0, ∀ e, 0 ≤ z t e := by
    suffices h : ∀ᶠ t : ℝ in 𝓝 0, ∀ e ∈ (univ : Finset E), 0 ≤ z t e by simpa using h
    apply (Filter.eventually_all_finset _).mpr
    intro e _
    by_cases h : x e = 0
    · have hnot : e ∉ M := fun he => (hpos e he).ne' h
      filter_upwards [] with t
      change 0 ≤ (1 + t) * x e + (-t) * m e
      simp [h, m, indicator, hnot]
    · have ht : 0 < z 0 e := by rw [hz0]; exact lt_of_le_of_ne (hx'.1 e) (Ne.symm h)
      exact (continuous_const.continuousAt.eventually_lt
        (((continuous_apply e).comp hcont).continuousAt) ht).mono
        (fun _ h => le_of_lt h)
  have hcut : ∀ᶠ t : ℝ in 𝓝 0, ∀ U ⊆ W, Odd U.card → 1 ≤ weight (border g U) (z t) := by
    suffices h : ∀ᶠ t : ℝ in 𝓝 0, ∀ U ∈ (univ : Finset (Finset V)), U ⊆ W →
        Odd U.card → 1 ≤ weight (border g U) (z t) by simpa using h
    apply (Filter.eventually_all_finset _).mpr
    intro U _
    by_cases h : U ⊆ W ∧ Odd U.card
    · have ho := odd_compl h.1 (feasible_even g W hx') h.2
      by_cases hs : 1 < U.card ∧ 1 < (W \ U).card
      · have ht : 1 < weight (border g U) (z 0) := by
          rw [hz0]; exact hslack U h.1 h.2 hs.1 hs.2
        filter_upwards [continuous_const.continuousAt.eventually_lt
          (((continuous_weight (border g U)).comp hcont).continuousAt) ht] with t ht _ _
        exact ht.le
      · filter_upwards [] with t _ _
        have hcase : U.card = 1 ∨ (W \ U).card = 1 := by
          have h₁ := h.2.pos
          have h₂ := ho.pos
          omega
        rcases hcase with h₁ | h₂
        · obtain ⟨v, rfl⟩ := card_eq_one.mp h₁
          rw [border_singleton_weight g W _ (hzero t), hdeg t v (h.1 (by simp))]
        · obtain ⟨v, hv⟩ := card_eq_one.mp h₂
          have hmem : v ∈ W \ U := by rw [hv]; simp
          rw [← border_compl_weight g W U _ (hzero t), hv,
            border_singleton_weight g W _ (hzero t), hdeg t v (mem_sdiff.mp hmem).1]
    · filter_upwards [] with _ h₁ h₂
      exact (h ⟨h₁, h₂⟩).elim
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, Feasible g W (z t) := by
    filter_upwards [hcoord, hcut] with t ha hb
    exact ⟨ha, hzero t, hdeg t, hb⟩
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  obtain ⟨t, ht, htε⟩ := exists_between hε
  have hzt : Feasible g W (z t) := hnear (by simpa [Real.dist_eq, abs_of_pos ht])
  have hp : 0 < 1 + t := by positivity
  have hseg : x ∈ openSegment ℝ m (z t) := by
    refine ⟨t / (1 + t), 1 / (1 + t), div_pos ht hp, div_pos one_pos hp, ?_, ?_⟩
    · field_simp
      ring
    · ext e
      change t / (1 + t) * m e + 1 / (1 + t) * ((1 + t) * x e + (-t) * m e) = x e
      field_simp
      ring
  exact ⟨M, hM, (hx.2 m hm (z t) hzt hseg).symm⟩

/-- Edmonds' perfect matching polytope theorem for a graph with labelled edges. -/
private theorem fractional_matching [Fintype V] (g : E → V × V) (W : Finset V) (x : E → ℝ)
    (hx : Feasible g W x) :
    x ∈ convexHull ℝ (matchingPoints g W) := by
  classical
  suffices h : ∀ (n : ℕ) (W : Finset V), W.card = n → ∀ g : E → V × V,
      {x | Feasible g W x} ⊆ convexHull ℝ (matchingPoints g W) from h W.card W rfl g hx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hW g
    have hfin : (matchingPoints g W).Finite := by
      refine (Set.finite_range (indicator (E := E))).subset ?_
      rintro y ⟨M, _, rfl⟩
      exact ⟨M, rfl⟩
    rw [← closure_convexHull_extremePoints (feasible_compact g W) (feasible_convex g W)]
    apply closure_minimal _ (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
    apply convexHull_min (𝕜 := ℝ) _ (convex_convexHull ℝ _)
    intro y hy
    by_cases hs : ∀ U ⊆ W, Odd U.card → 1 < U.card → 1 < (W \ U).card →
        1 < weight (border g U) y
    · exact subset_convexHull ℝ _ (extreme_of_slack g W y hy hs)
    · push Not at hs
      obtain ⟨U, hU, ho, hc, hcc, ht⟩ := hs
      have hfeas : Feasible g W y := hy.1
      have he := feasible_even g W hfeas
      have hco := odd_compl hU he ho
      have ht' := le_antisymm ht (hfeas.2.2.2 U hU ho)
      obtain ⟨l, hl⟩ := card_pos.mp (by omega : 0 < U.card)
      obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < (W \ U).card)
      have hrU : r ∉ U := (mem_sdiff.mp hr).2
      have hlU : l ∉ W \ U := by simp [hl]
      have hh := card_sdiff_of_subset hU
      refine tight_cut_glue g W U l r y hfeas hU hl hr ?_ ?_
      · apply ih (insert r U).card (by rw [card_insert_of_notMem hrU]; omega) _ rfl
        exact tight_cut_contraction g W U r y hfeas hU hr hco ht'
      · apply ih (insert l (W \ U)).card (by rw [card_insert_of_notMem hlU]; omega) _ rfl
        have hcompl : W \ (W \ U) = U := by ext v; simp; aesop
        have hh' := tight_cut_contraction g W (W \ U) l y hfeas sdiff_subset
          (hcompl.symm ▸ hl) (hcompl.symm ▸ ho)
          ((border_compl_weight g W U y hfeas.2.1).trans ht')
        simpa only [Set.mem_ofPred_eq, hcompl] using hh'

omit [Fintype E] in
private lemma weight_expectation {ι : Type} [Fintype ι] (S : Finset E)
    (w : ι → ℝ) (M : ι → Finset E) :
    weight S (∑ i, w i • indicator (M i)) =
      ∑ i, w i * ((M i ∩ S).card : ℝ) := by
  simp only [weight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  congr 1
  exact weight_indicator S (M i)

private lemma choose_matching_of_convex_combination (g : E → V × V) (W : Finset V)
    (x : E → ℝ) (C : Finset E) (hx : x ∈ convexHull ℝ (matchingPoints g W)) :
    ∃ M, Matching g W M ∧ ((M ∩ C).card : ℝ) ≤ weight C x ∧
      ∀ U ⊆ W, Odd U.card → weight (border g U) x = 1 →
        (M ∩ border g U).card = 1 := by
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hz' (i : ι) : ∃ M, Matching g W M ∧ z i = indicator M := hz i
  choose M hM hzi using hz'
  simp_rw [hzi] at hsum
  have havg (S : Finset E) :
      weight S x = ∑ i, w i * ((M i ∩ S).card : ℝ) := by
    rw [← hsum, weight_expectation]
  have hsome : ∃ i, 0 < w i := by
    by_contra hn
    push Not at hn
    have hzero (i : ι) : w i = 0 := le_antisymm (hn i) (hw₀ i)
    simp [hzero] at hw₁
  have hsmall : ∃ i, 0 < w i ∧ ((M i ∩ C).card : ℝ) ≤ weight C x := by
    by_contra hn
    push Not at hn
    obtain ⟨k, hk⟩ := hsome
    have hb (i : ι) : w i * weight C x ≤ w i * ((M i ∩ C).card : ℝ) := by
      rcases (hw₀ i).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hn i h).le (hw₀ i)
    have hlt : ∑ i, w i * weight C x < ∑ i, w i * ((M i ∩ C).card : ℝ) :=
      sum_lt_sum (fun i _ => hb i)
        ⟨k, mem_univ _, mul_lt_mul_of_pos_left (hn k hk) hk⟩
    rw [← sum_mul, hw₁, one_mul, ← havg] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨k, hk, hkC⟩ := hsmall
  refine ⟨M k, hM k, hkC, fun U hU hodd ht => ?_⟩
  have hbound (i : ι) : 1 ≤ ((M i ∩ border g U).card : ℝ) := by
    simpa [weight_indicator] using (matching_feasible g W (M i) (hM i)).2.2.2 U hU hodd
  have hle : ((M k ∩ border g U).card : ℝ) ≤ 1 := by
    by_contra hn
    have hlt : ∑ i, w i < ∑ i, w i * ((M i ∩ border g U).card : ℝ) :=
      sum_lt_sum (fun i _ => by simpa using mul_le_mul_of_nonneg_left (hbound i) (hw₀ i))
        ⟨k, mem_univ _, by simpa using mul_lt_mul_of_pos_left (lt_of_not_ge hn) hk⟩
    rw [hw₁, ← havg, ht] at hlt
    exact (lt_irrefl _ hlt)
  exact_mod_cast le_antisymm hle (hbound k)

end Fractional

section Ports

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private def port (g : E → V × V) (p : E × Bool) : V :=
  if p.2 then (g p.1).2 else (g p.1).1

private def external (E : Type) (e : E) : (E × Bool) × (E × Bool) := ((e, false), (e, true))

private def internal (r : Equiv.Perm (E × Bool)) (p : E × Bool) :
    (E × Bool) × (E × Bool) := (p, r p)

private abbrev expanded (r : Equiv.Perm (E × Bool)) :
    E ⊕ (E × Bool) → (E × Bool) × (E × Bool) := Sum.elim (external E) (internal r)

private def liftPorts (g : E → V × V) (U : Finset V) : Finset (E × Bool) :=
  univ.filter (fun p => port g p ∈ U)

private lemma external_star (p : E × Bool) : star (external E) p = {p.1} := by
  obtain ⟨e, b⟩ := p
  cases b <;> ext f <;> simp [star, external]

private lemma internal_star (r : Equiv.Perm (E × Bool)) (p : E × Bool) :
    star (internal r) p = {p, r.symm p} := by
  ext q
  have h : q ∈ star (internal r) p ↔ q = p ∨ r q = p := mem_filter_univ _
  rw [h, mem_insert, mem_singleton]
  exact or_congr Iff.rfl r.eq_symm_apply.symm

private lemma border_expanded_left (r : Equiv.Perm (E × Bool)) (Q : Finset (E × Bool)) :
    (border (expanded r) Q).toLeft = border (external E) Q := by
  ext e
  simp only [mem_toLeft, border, mem_filter, mem_univ, true_and]
  rfl

private lemma border_expanded_right (r : Equiv.Perm (E × Bool)) (Q : Finset (E × Bool)) :
    (border (expanded r) Q).toRight = border (internal r) Q := by
  ext e
  simp only [mem_toRight, border, mem_filter, mem_univ, true_and]
  rfl

omit [Fintype V] in
private lemma border_external_lift (g : E → V × V) (U : Finset V) :
    border (external E) (liftPorts g U) = border g U := by
  ext e
  have h₁ : e ∈ border (external E) (liftPorts g U) ↔
      ¬ ((e, false) ∈ liftPorts g U ↔ (e, true) ∈ liftPorts g U) := mem_filter_univ _
  have h₂ : e ∈ border g U ↔ ¬ ((g e).1 ∈ U ↔ (g e).2 ∈ U) := mem_filter_univ _
  have h₃ : (e, false) ∈ liftPorts g U ↔ (g e).1 ∈ U := by
    exact mem_filter_univ _
  have h₄ : (e, true) ∈ liftPorts g U ↔ (g e).2 ∈ U := by
    exact mem_filter_univ _
  rw [h₁, h₂, h₃, h₄]

omit [Fintype V] in
private lemma border_internal_lift (g : E → V × V) (r : Equiv.Perm (E × Bool))
    (hr : ∀ p, port g (r p) = port g p) (U : Finset V) :
    border (internal r) (liftPorts g U) = ∅ := by
  ext e
  simp [border, internal, liftPorts, hr]

private lemma sum_stars_card {P L : Type} [DecidableEq P] [Fintype L]
    (g : L → P × P) (U : Finset P) (h : ∀ e, (g e).1 ≠ (g e).2) :
    ∑ v ∈ U, (star g v).card = 2 * (inside g U).card + (border g U).card := by
  have hr := sum_stars g U (fun _ => 1) (fun e he => (h e he).elim)
  simp only [weight, sum_const, nsmul_eq_mul, mul_one] at hr
  exact_mod_cast hr

private lemma external_border_parity (Q : Finset (E × Bool)) :
    Q.card % 2 = (border (external E) Q).card % 2 := by
  have h := sum_stars_card (external E) Q (by simp [external])
  simp [external_star] at h
  omega

private lemma internal_border_even (r : Equiv.Perm (E × Bool)) (Q : Finset (E × Bool))
    (hr : ∀ p, r p ≠ p) : Even (border (internal r) Q).card := by
  have h := sum_stars_card (internal r) Q (fun p => (hr p).symm)
  have hs (p) : (star (internal r) p).card = 2 := by
    rw [internal_star, card_insert_of_notMem]
    · simp
    · simpa using fun hp : p = r.symm p => hr p (by rw [hp, r.apply_symm_apply, ← hp])
  simp only [hs, sum_const, smul_eq_mul] at h
  rw [Nat.even_iff]
  omega

omit [Fintype V] in
private lemma expanded_feasible (g : E → V × V) (r : Equiv.Perm (E × Bool))
    (hfix : ∀ p, r p ≠ p)
    (horbit : ∀ p q, port g p = port g q → ∃ n : ℕ, (r ^ n) p = q)
    (hbridge : ∀ U : Finset V, (border g U).card ≠ 1) :
    Feasible (expanded r) univ (fun _ => (1 / 3 : ℝ)) := by
  refine ⟨fun _ => by norm_num, fun e he => ?_, fun p _ => ?_, fun Q _ ho => ?_⟩
  · exfalso
    apply he
    cases e with
    | inl e => simp [valid, expanded, external]
    | inr p => simpa [valid, expanded, internal] using (hfix p).symm
  · have hs : (star (expanded r) p).card = 3 := by
      rw [← card_toLeft_add_card_toRight]
      have h₁ : (star (expanded r) p).toLeft = star (external E) p := by
        ext e
        simp only [mem_toLeft, star, mem_filter, mem_univ, true_and]
        rfl
      have h₂ : (star (expanded r) p).toRight = star (internal r) p := by
        ext e
        simp only [mem_toRight, star, mem_filter, mem_univ, true_and]
        rfl
      have hn : p ≠ r.symm p := fun hp => hfix p ((congrArg r hp).trans (r.apply_symm_apply p))
      simp [h₁, h₂, external_star, internal_star, hn]
    simp [weight, hs]
  · have hpar := external_border_parity Q
    rw [Nat.odd_iff] at ho
    have hpos : 1 ≤ (border (external E) Q).card := by omega
    have he := internal_border_even r Q hfix
    have htot : 3 ≤ (border (expanded r) Q).card := by
      rw [← card_toLeft_add_card_toRight, border_expanded_left, border_expanded_right]
      by_cases hz : (border (internal r) Q).card = 0
      · have hstep (p : E × Bool) : p ∈ Q ↔ r p ∈ Q := by
          by_contra hn
          have hm : p ∈ border (internal r) Q := mem_filter.mpr ⟨mem_univ _, hn⟩
          exact (card_pos.mpr ⟨p, hm⟩).ne' hz
        have hiter (n : ℕ) (p : E × Bool) : p ∈ Q ↔ (r ^ n) p ∈ Q := by
          induction n with
          | zero => simp
          | succ n ih =>
            simpa [pow_succ', Equiv.Perm.mul_apply] using ih.trans (hstep ((r ^ n) p))
        have hQ : Q = liftPorts g (Q.image (port g)) := by
          ext p
          simp only [liftPorts, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · exact fun hp => ⟨p, hp, rfl⟩
          · rintro ⟨q, hq, heq⟩
            obtain ⟨n, hn⟩ := horbit q p heq
            exact hn ▸ (hiter n q).mp hq
        have hne : (border (external E) Q).card ≠ 1 := by
          rw [hQ, border_external_lift]
          exact hbridge _
        omega
      · rw [Nat.even_iff] at he
        omega
    simp only [weight, sum_const, nsmul_eq_mul]
    have hreal : (3 : ℝ) ≤ ((border (expanded r) Q).card : ℝ) := by exact_mod_cast htot
    linarith

omit [Fintype V] in
private lemma exists_rotation (g : E → V × V) (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (hbridge : ∀ U : Finset V, (border g U).card ≠ 1) :
    ∃ r : Equiv.Perm (E × Bool), (∀ p, port g (r p) = port g p) ∧ (∀ p, r p ≠ p) ∧
      ∀ p q, port g p = port g q → ∃ n : ℕ, (r ^ n) p = q := by
  let F (v : V) := {p : E × Bool // port g p = v}
  let c (v : V) : F v ≃ Fin (Fintype.card (F v)) := Fintype.equivFin _
  let rot (v : V) : Equiv.Perm (F v) := (c v).symm.permCongr (finRotate (Fintype.card (F v)))
  let r := (Equiv.sigmaFiberEquiv (port g)).permCongr (Equiv.Perm.sigmaCongrRight rot)
  have hr (v : V) (p : F v) : r p.val = (rot v p).val := by
    rcases p with ⟨p, hp⟩
    change port g p = v at hp
    subst v
    rfl
  have hcard (v : V) (p : F v) : 2 ≤ Fintype.card (F v) := by
    have hpos : 0 < Fintype.card (F v) := Fintype.card_pos_iff.mpr ⟨p⟩
    have hQ : (liftPorts g {v}).card = Fintype.card (F v) := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (by intro q; simp [liftPorts])
    have h := sum_stars_card (external E) (liftPorts g {v}) (by simp [external])
    have hi : inside (external E) (liftPorts g {v}) = ∅ := by
      ext e
      have hn : ¬ ((g e).1 = v ∧ (g e).2 = v) :=
        fun he => hloop e (he.1.trans he.2.symm)
      simp [inside, external, liftPorts, port, hn]
    simp [external_star, hi, border_external_lift, hQ] at h
    have hn := hbridge {v}
    omega
  have hfix (v : V) (p : F v) : finRotate (Fintype.card (F v)) (c v p) ≠ c v p := by
    have hm : c v p ∈ (finRotate (Fintype.card (F v))).support := by
      rw [support_finRotate_of_le (hcard v p)]
      exact mem_univ _
    simpa only [Equiv.Perm.mem_support] using hm
  have hcomm (v : V) (p : F v) : c v (rot v p) = finRotate (Fintype.card (F v)) (c v p) := by
    simp [rot]
  refine ⟨r, fun p => ?_, fun p => ?_, fun p q hpq => ?_⟩
  · let p' : F (port g p) := ⟨p, rfl⟩
    exact (congrArg (port g) (hr _ p')).trans (rot _ p').property
  · let p' : F (port g p) := ⟨p, rfl⟩
    intro hp
    have he : rot (port g p) p' = p' := Subtype.ext ((hr _ p').symm.trans hp)
    exact hfix _ p' ((hcomm _ p').symm.trans (congrArg (c _) he))
  · let v := port g p
    let p' : F v := ⟨p, rfl⟩
    let q' : F v := ⟨q, hpq.symm⟩
    obtain ⟨n, hn⟩ := (isCycle_finRotate_of_le (hcard v p')).exists_pow_eq
      (hfix v p') (hfix v q')
    have hpow (k : ℕ) :
        ∀ a : F v, (r ^ k) a.val =
          ((c v).symm ((finRotate (Fintype.card (F v)) ^ k) (c v a))).val := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro a
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hr]
        simp [pow_succ', Equiv.Perm.mul_apply, rot]
    refine ⟨n, ?_⟩
    have hp := hpow n p'
    rw [hn, Equiv.symm_apply_apply] at hp
    exact hp

omit [Fintype V] in
private theorem projected_matching (g : E → V × V)
    (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (hbridge : ∀ U : Finset V, (border g U).card ≠ 1)
    (hfrac : ∀ (r : Equiv.Perm (E × Bool)),
      Feasible (expanded r) univ (fun _ => (1 / 3 : ℝ)) →
      (fun _ => (1 / 3 : ℝ)) ∈ convexHull ℝ (matchingPoints (expanded r) univ)) :
    ∃ J : Finset E, (∀ v, (J ∩ star g v).card % 2 = (star g v).card % 2) ∧
      3 * J.card ≤ Fintype.card E ∧
      ∀ U : Finset V, (border g U).card = 3 → (J ∩ border g U).card = 1 := by
  obtain ⟨r, hr, hfix, horbit⟩ := exists_rotation g hloop hbridge
  let C : Finset (E ⊕ (E × Bool)) := univ.map Function.Embedding.inl
  obtain ⟨M, hM, hsmall, htight⟩ := choose_matching_of_convex_combination (expanded r) univ
    (fun _ => (1 / 3 : ℝ)) C (hfrac r (expanded_feasible g r hfix horbit hbridge))
  have hweight (S : Finset (E ⊕ (E × Bool))) :
      weight S (fun _ => (1 / 3 : ℝ)) = S.card / 3 := by
    simp [weight, div_eq_mul_inv]
  have hc : (M ∩ C).card = M.toLeft.card := by
    rw [← card_toLeft_add_card_toRight, toLeft_inter, toRight_inter]
    have h₁ : C.toLeft = univ := by ext e; simp [C, mem_toLeft]
    have h₂ : C.toRight = ∅ := by ext e; simp [C, mem_toRight]
    simp [h₁, h₂]
  rw [hc, hweight, show C.card = Fintype.card E by simp [C]] at hsmall
  have hsize : 3 * M.toLeft.card ≤ Fintype.card E := by
    exact_mod_cast (show (3 : ℝ) * M.toLeft.card ≤ Fintype.card E by linarith)
  have hcut (U : Finset V) :
      (border (expanded r) (liftPorts g U)).card = (border g U).card := by
    rw [← card_toLeft_add_card_toRight, border_expanded_left, border_expanded_right,
      border_external_lift, border_internal_lift g r hr]
    simp
  have hproj (U : Finset V) :
      (M ∩ border (expanded r) (liftPorts g U)).card = (M.toLeft ∩ border g U).card := by
    rw [← card_toLeft_add_card_toRight, toLeft_inter, toRight_inter, border_expanded_left,
      border_expanded_right, border_external_lift, border_internal_lift g r hr]
    simp
  have hpar (U : Finset V) : (liftPorts g U).card % 2 = (border g U).card % 2 := by
    simpa only [border_external_lift] using external_border_parity (liftPorts g U)
  refine ⟨M.toLeft, fun v => ?_, hsize, fun U hU => ?_⟩
  · have hs : border g {v} = star g v := by
      ext e
      simp only [border, star, mem_filter, mem_univ, true_and, mem_singleton]
      by_cases h₁ : (g e).1 = v <;> by_cases h₂ : (g e).2 = v
      · exact (hloop e (h₁.trans h₂.symm)).elim
      all_goals simp [h₁, h₂]
    have h := matching_border (expanded r) univ M hM (liftPorts g {v}) (subset_univ _)
    rw [hproj, hpar, hs] at h
    exact h.symm
  · have ho : Odd (liftPorts g U).card := by rw [Nat.odd_iff, hpar, hU]
    have hw : weight (border (expanded r) (liftPorts g U)) (fun _ => (1 / 3 : ℝ)) = 1 := by
      rw [hweight, hcut, hU]
      norm_num
    exact hproj U ▸ htight (liftPorts g U) (subset_univ _) ho hw

end Ports

-- The complement of a parity-preserving join has the required vertex degrees.
private theorem target_of_join
    (hjoin : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBridgeless →
      ∃ J : Finset (Sym2 V), J ⊆ G.edgeFinset ∧
        (∀ v, (J.filter (v ∈ ·)).card % 2 = (G.edgeFinset.filter (v ∈ ·)).card % 2) ∧
        3 * J.card ≤ G.edgeFinset.card ∧
        ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
          (J.filter (crosses U)).card = 1) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBridgeless →
      ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧
        (∀ v, Even (A.filter (v ∈ ·)).card) ∧
        2 * G.edgeFinset.card ≤ 3 * A.card ∧
        ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
          (A.filter (crosses U)).Nonempty := by
  intro V _ _ G _ hG
  obtain ⟨J, hJ, hpar, hcard, hcuts⟩ := hjoin V G hG
  have hdiff (p : Sym2 V → Prop) [DecidablePred p] :
      ((G.edgeFinset \ J).filter p).card =
        (G.edgeFinset.filter p).card - (J.filter p).card := by
    rw [show (G.edgeFinset \ J).filter p = (G.edgeFinset.filter p) \ (J.filter p) by
      ext e
      simp only [mem_filter, mem_sdiff]
      tauto,
      card_sdiff_of_subset (filter_subset_filter p hJ)]
  refine ⟨G.edgeFinset \ J, sdiff_subset, fun v => ?_, ?_, fun U hU => ?_⟩
  · rw [hdiff, Nat.even_iff]
    have hp := hpar v
    have hle := card_le_card (filter_subset_filter (v ∈ ·) hJ)
    omega
  · rw [card_sdiff_of_subset hJ]
    omega
  · apply card_pos.mp
    rw [hdiff, hU, hcuts U hU]
    decide

private def FractionalMatchingHull : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : E → V × V) (W : Finset V) (x : E → ℝ),
    Feasible g W x → x ∈ convexHull ℝ (matchingPoints g W)

private theorem target_of_fractional_matching (hfrac : FractionalMatchingHull) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBridgeless →
      ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧
        (∀ v, Even (A.filter (v ∈ ·)).card) ∧
        2 * G.edgeFinset.card ≤ 3 * A.card ∧
        ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
          (A.filter (crosses U)).Nonempty := by
  apply target_of_join
  intro V _ _ G _ hG
  let E := ↥G.edgeFinset
  have hg (e : E) : ∃ z : V × V, s(z.1, z.2) = e.val := Sym2.mk_surjective e.val
  choose g hrep using hg
  let excl : E ↪ Sym2 V := ⟨Subtype.val, Subtype.val_injective⟩
  have hall : (univ : Finset E).map excl = G.edgeFinset := by
    ext e
    exact ⟨fun h => by obtain ⟨a, _, rfl⟩ := mem_map.mp h; exact a.property,
      fun h => mem_map.mpr ⟨⟨e, h⟩, mem_univ _, rfl⟩⟩
  have hloop (e : E) : (g e).1 ≠ (g e).2 := by
    have he := G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp e.property)
    rw [← hrep e, Sym2.mk_isDiag_iff] at he
    exact he
  have hcross (U : Finset V) (e : E) : e ∈ border g U ↔ crosses U (excl e) := by
    change e ∈ border g U ↔ crosses U e.val
    rw [← hrep e, crosses_mk]
    simp only [border, mem_filter, mem_univ, true_and]
    tauto
  have hstar (v : V) (e : E) : e ∈ star g v ↔ v ∈ excl e := by
    change e ∈ star g v ↔ v ∈ e.val
    rw [← hrep e]
    simp only [star, mem_filter, mem_univ, true_and, Sym2.mem_iff]
    exact or_congr eq_comm eq_comm
  have hcard {F : Finset E} {C : Finset E} {p : Sym2 V → Prop} [DecidablePred p]
      (hp : ∀ e, e ∈ C ↔ p (excl e)) : ((F.map excl).filter p).card = (F ∩ C).card := by
    rw [show (F.map excl).filter p = (F ∩ C).map excl by
      ext e
      simp only [mem_filter, mem_map, mem_inter]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, h⟩
        exact ⟨a, ⟨ha, (hp a).mpr h⟩, rfl⟩
      · rintro ⟨a, ⟨ha, h⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, (hp a).mp h⟩, card_map]
  have hb (U : Finset V) : (border g U).card ≠ 1 := by
    have hc := hcard (F := univ) (hcross U)
    rw [hall, univ_inter] at hc
    exact hc ▸ cut_card_ne_one hG U
  obtain ⟨J, hpar, hsize, hcuts⟩ := projected_matching g hloop hb (fun _ hx => hfrac _ _ _ _ _ hx)
  refine ⟨J.map excl, hall ▸ map_subset_map.mpr (subset_univ _), fun v => ?_, ?_, fun U hU => ?_⟩
  · have hs := hcard (F := univ) (p := fun e => v ∈ e) (hstar v)
    have h := (congrArg (fun S : Finset (Sym2 V) => (S.filter (v ∈ ·)).card) hall).symm.trans hs
    rw [univ_inter] at h
    rw [hcard (p := fun e => v ∈ e) (hstar v), h]
    exact hpar v
  · rw [card_map]
    change 3 * J.card ≤ Fintype.card ↥G.edgeFinset at hsize
    rwa [Fintype.card_coe] at hsize
  · rw [hcard (hcross U)]
    apply hcuts
    rwa [← hall, hcard (hcross U), univ_inter] at hU

theorem target :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBridgeless →
      ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧
        (∀ v, Even (A.filter (v ∈ ·)).card) ∧
        2 * G.edgeFinset.card ≤ 3 * A.card ∧
        ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
          (A.filter (crosses U)).Nonempty :=
  target_of_fractional_matching (fun _ _ _ _ _ _ g W x hx => fractional_matching g W x hx)

end BJJH1

theorem sub_H1 : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1.H1 := BJJH1.target


namespace OMA.AlonTarsi

private abbrev Label := ZMod 2 × ZMod 2

private def matrixMap (m : Label × Label) (v : Label) : Label :=
  (m.1.1 * v.1 + m.1.2 * v.2, m.2.1 * v.1 + m.2.2 * v.2)

private def matrixHom (m : Label × Label) : Label →+ Label where
  toFun := matrixMap m
  map_zero' := by simp [matrixMap]
  map_add' x y := by
    ext <;> simp [matrixMap, mul_add] <;> ring

/-- Two nonzero binary flow labels can be aligned without introducing a zero label. -/
private theorem align_labels (a b : Label) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ T : Label →+ Label, T b = a ∧ ∀ x : Label, x ≠ 0 → T x ≠ 0 := by
  have table : ∀ a b : Label, a ≠ 0 → b ≠ 0 →
      ∃ m : Label × Label, matrixMap m b = a ∧
        ∀ x : Label, x ≠ 0 → matrixMap m x ≠ 0 := by decide +kernel
  obtain ⟨m, hm, hn⟩ := table a b ha hb
  exact ⟨matrixHom m, hm, hn⟩

private theorem eq_of_sum_zero (a b : Label) (h : a + b = 0) : a = b :=
  (by decide +kernel : ∀ a b : Label, a + b = 0 → a = b) a b h

private theorem glue_aligned {E V : Type*} [DecidableEq E]
    (left right : Finset E) (incidence : V → Finset E) (hl hr : E → Label)
    (hl_ne : ∀ i ∈ left, hl i ≠ 0) (hr_ne : ∀ i ∈ right, hr i ≠ 0)
    (agree : ∀ i ∈ left ∩ right, hl i = hr i)
    (localParity : ∀ v, (incidence v ⊆ left ∧ ∑ i ∈ incidence v, hl i = 0) ∨
      (incidence v ⊆ right ∧ ∑ i ∈ incidence v, hr i = 0)) :
    ∃ h : E → Label, (∀ i ∈ left ∪ right, h i ≠ 0) ∧
      ∀ v, ∑ i ∈ incidence v, h i = 0 := by
  let h : E → Label := fun i => if i ∈ left then hl i else hr i
  have onLeft (i : E) (hi : i ∈ left) : h i = hl i := by simp [h, hi]
  have onRight (i : E) (hi : i ∈ right) : h i = hr i := by
    by_cases hli : i ∈ left
    · exact (onLeft i hli).trans (agree i (Finset.mem_inter.mpr ⟨hli, hi⟩))
    · simp [h, hli]
  refine ⟨h, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact onLeft i hi ▸ hl_ne i hi
    · exact onRight i hi ▸ hr_ne i hi
  · intro v
    rcases localParity v with ⟨hs, hz⟩ | ⟨hs, hz⟩
    · exact (Finset.sum_congr rfl fun i hi => onLeft i (hs hi)).trans hz
    · exact (Finset.sum_congr rfl fun i hi => onRight i (hs hi)).trans hz

/-- A two-edge separator can be glued when each original incidence set is retained
on one side and the two local labelings are even on that incidence set. -/
private theorem glue_two_edges {E V : Type*} [DecidableEq E]
    (left right : Finset E) (e f : E) (incidence : V → Finset E)
    (overlap : left ∩ right = {e, f})
    (hl : E → Label) (hr : E → Label)
    (hl_ne : ∀ i ∈ left, hl i ≠ 0) (hr_ne : ∀ i ∈ right, hr i ≠ 0)
    (hl_cut : hl e + hl f = 0) (hr_cut : hr e + hr f = 0)
    (localParity : ∀ v, (incidence v ⊆ left ∧ ∑ i ∈ incidence v, hl i = 0) ∨
      (incidence v ⊆ right ∧ ∑ i ∈ incidence v, hr i = 0)) :
    ∃ h : E → Label, (∀ i ∈ left ∪ right, h i ≠ 0) ∧
      ∀ v, ∑ i ∈ incidence v, h i = 0 := by
  have he : e ∈ left ∩ right := by rw [overlap]; simp
  obtain ⟨T, hT, hT_ne⟩ := align_labels (hl e) (hr e)
    (hl_ne e (Finset.mem_inter.mp he).1) (hr_ne e (Finset.mem_inter.mp he).2)
  have agree (i : E) (hi : i ∈ left ∩ right) : hl i = T (hr i) := by
    rw [overlap] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hT.symm
    · obtain rfl := Finset.mem_singleton.mp hi
      rw [← eq_of_sum_zero _ _ hl_cut, ← eq_of_sum_zero _ _ hr_cut]
      exact hT.symm
  apply glue_aligned left right incidence hl (T ∘ hr) hl_ne
    (fun i hi => hT_ne _ (hr_ne i hi)) agree
  intro v
  rcases localParity v with ⟨hs, hz⟩ | ⟨hs, hz⟩
  · exact Or.inl ⟨hs, hz⟩
  · exact Or.inr ⟨hs, by simp only [Function.comp_apply, ← map_sum, hz, map_zero]⟩

private theorem support_parity {E : Type*} (s : Finset E) (f : E → ZMod 2) :
    (∑ e ∈ s, f e) = 0 ↔ Even (s.filter fun e => f e ≠ 0).card := by
  have bit : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0 := by decide
  have hsum : (∑ e ∈ s, f e) = ∑ e ∈ s, (if f e ≠ 0 then 1 else 0) :=
    Finset.sum_congr rfl fun e _ => bit (f e)
  rw [hsum, Finset.sum_boole, ZMod.natCast_eq_zero_iff_even]

private theorem sum_fst {E : Type*} (s : Finset E) (h : E → Label) :
    (∑ e ∈ s, h e).1 = ∑ e ∈ s, (h e).1 :=
  map_sum (AddMonoidHom.fst (ZMod 2) (ZMod 2)) h s

private theorem sum_snd {E : Type*} (s : Finset E) (h : E → Label) :
    (∑ e ∈ s, h e).2 = ∑ e ∈ s, (h e).2 :=
  map_sum (AddMonoidHom.snd (ZMod 2) (ZMod 2)) h s

/-- Binary flow coordinates give exactly the two even edge sets in the target. -/
private theorem even_cover_iff_labels {V E : Type*} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) :
    (∃ D₁ D₂ : Finset E, (∀ v, Even (D₁.filter (fun e => v ∈ ends e)).card) ∧
        (∀ v, Even (D₂.filter (fun e => v ∈ ends e)).card) ∧
        ∀ e, e ∈ D₁ ∨ e ∈ D₂) ↔
    (∃ h : E → Label, (∀ e, h e ≠ 0) ∧
      ∀ v, ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), h e = 0) := by
  classical
  constructor
  · rintro ⟨D₁, D₂, even₁, even₂, cover⟩
    let h : E → Label := fun e => (if e ∈ D₁ then 1 else 0, if e ∈ D₂ then 1 else 0)
    refine ⟨h, ?_, ?_⟩
    · intro e hz
      rcases cover e with h₁ | h₂
      · simpa [h, h₁] using congrArg Prod.fst hz
      · simpa [h, h₂] using congrArg Prod.snd hz
    · intro v
      ext <;> simp only [sum_fst, sum_snd, Prod.fst_zero, Prod.snd_zero]
      · apply (support_parity _ _).mpr
        convert even₁ v using 2
        ext e
        by_cases he : e ∈ D₁ <;> simp [h, he]
      · apply (support_parity _ _).mpr
        convert even₂ v using 2
        ext e
        by_cases he : e ∈ D₂ <;> simp [h, he]
  · rintro ⟨h, hn, hz⟩
    refine ⟨Finset.univ.filter (fun e => (h e).1 ≠ 0),
      Finset.univ.filter (fun e => (h e).2 ≠ 0), ?_, ?_, ?_⟩
    · intro v
      have hf := (support_parity _ _).mp
        (show (∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), (h e).1) = 0 by
          simpa [sum_fst] using congrArg Prod.fst (hz v))
      simpa [Finset.filter_filter, and_comm] using hf
    · intro v
      have hf := (support_parity _ _).mp
        (show (∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), (h e).2) = 0 by
          simpa [sum_snd] using congrArg Prod.snd (hz v))
      simpa [Finset.filter_filter, and_comm] using hf
    · intro e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra! hab
      exact hn e (Prod.ext hab.1 hab.2)

/-- The cut consists of edges with exactly one endpoint in the vertex set. -/
private def cut {V E : Type*} [DecidableEq V] (ends : E → Sym2 V)
    (edges : Finset E) (U : Finset V) : Finset E :=
  edges.filter fun e => (U.filter fun v => v ∈ ends e).card = 1

/-- Summing vertex parity over one side cancels edges internal to that side. -/
private theorem sum_cut_eq_zero {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (h : E → Label) (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (parity : ∀ v ∈ U, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0) :
    ∑ e ∈ cut ends edges U, h e = 0 := by
  classical
  calc
    ∑ e ∈ cut ends edges U, h e =
        ∑ e ∈ edges, ∑ v ∈ U, if v ∈ ends e then h e else 0 := by
      rw [cut, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_filter, Finset.sum_const]
      let m := (U.filter fun v => v ∈ ends e).card
      change (if m = 1 then h e else 0) = m • h e
      have hm : m ≤ 2 := by
        rw [← Sym2.card_toFinset_of_not_isDiag _ (loopless e he)]
        apply Finset.card_le_card
        intro v hv
        exact Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      have ht : ∀ m : Fin 3, ∀ a : Label, (if m.val = 1 then a else 0) = m.val • a := by
        decide +kernel
      exact ht ⟨m, by omega⟩ (h e)
    _ = ∑ v ∈ U, ∑ e ∈ edges, if v ∈ ends e then h e else 0 := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      rw [← Finset.sum_filter]
      exact parity v hv

private theorem labels_eq_on_two_edge_cut {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (h : E → Label) (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (parity : ∀ v ∈ U, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0)
    {e f : E} (hef : e ≠ f) (hcut : cut ends edges U = {e, f}) : h e = h f := by
  apply eq_of_sum_zero
  have hz := sum_cut_eq_zero ends edges U h loopless parity
  simpa [hcut, Finset.sum_insert, hef] using hz

private theorem coordinate_of_fundamental_cycles {V E : Type*}
    [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (tree : Finset E) (cycle : E → Finset E)
    (contains : ∀ e ∉ tree, e ∈ cycle e)
    (offTree : ∀ e ∉ tree, ∀ f ∈ cycle e, f = e ∨ f ∈ tree)
    (even : ∀ e ∉ tree, ∀ v, Even ((cycle e).filter (fun f => v ∈ ends f)).card) :
    ∃ h : E → ZMod 2, (∀ e ∉ tree, h e = 1) ∧
      ∀ v, ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), h e = 0 := by
  let outside : Finset E := Finset.univ.filter (fun e => e ∉ tree)
  let bit : E → E → ZMod 2 := fun c e => if e ∈ cycle c then 1 else 0
  refine ⟨fun e => ∑ c ∈ outside, bit c e, ?_, ?_⟩
  · intro e he
    change (∑ c ∈ outside, bit c e) = 1
    rw [Finset.sum_eq_single e]
    · simp [bit, contains e he]
    · intro c hc hce
      have hct : c ∉ tree := (Finset.mem_filter.mp hc).2
      have hm : e ∉ cycle c := by
        intro hem
        rcases offTree c hct e hem with hac | hat
        · exact hce hac.symm
        · exact he hat
      simp [bit, hm]
    · simp [outside, he]
  · intro v
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro c hc
    have hct : c ∉ tree := (Finset.mem_filter.mp hc).2
    have heq : (Finset.univ.filter (fun e => v ∈ ends e)) ∩ cycle c =
        (cycle c).filter (fun e => v ∈ ends e) := by
      ext e
      simp [and_comm]
    simpa [bit, Finset.sum_boole, ZMod.natCast_eq_zero_iff_even, heq] using even c hct v

/-- Two disjoint trees give an even cover once their fundamental cycles are supplied. -/
private theorem even_cover_of_fundamental_cycles {V E : Type*}
    [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (T : Fin 2 → Finset E) (C : Fin 2 → E → Finset E)
    (disjoint : Disjoint (T 0) (T 1))
    (contains : ∀ i e, e ∉ T i → e ∈ C i e)
    (offTree : ∀ i e, e ∉ T i → ∀ f ∈ C i e, f = e ∨ f ∈ T i)
    (even : ∀ i e, e ∉ T i → ∀ v, Even ((C i e).filter (fun f => v ∈ ends f)).card) :
    ∃ D₁ D₂ : Finset E, (∀ v, Even (D₁.filter (fun e => v ∈ ends e)).card) ∧
        (∀ v, Even (D₂.filter (fun e => v ∈ ends e)).card) ∧
        ∀ e, e ∈ D₁ ∨ e ∈ D₂ := by
  obtain ⟨h₁, out₁, zero₁⟩ :=
    coordinate_of_fundamental_cycles ends (T 0) (C 0) (contains 0) (offTree 0) (even 0)
  obtain ⟨h₂, out₂, zero₂⟩ :=
    coordinate_of_fundamental_cycles ends (T 1) (C 1) (contains 1) (offTree 1) (even 1)
  apply (even_cover_iff_labels ends).mpr
  refine ⟨fun e => (h₁ e, h₂ e), ?_, ?_⟩
  · intro e hz
    by_cases h : e ∈ T 0
    · have hnot : e ∉ T 1 := fun he => (Finset.disjoint_left.mp disjoint) h he
      simpa [out₂ e hnot] using congrArg Prod.snd hz
    · simpa [out₁ e h] using congrArg Prod.fst hz
  · intro v
    exact Prod.ext (by simpa only [sum_fst, Prod.fst_zero] using zero₁ v)
      (by simpa only [sum_snd, Prod.snd_zero] using zero₂ v)

private theorem one_endpoint_iff {V : Type*} [DecidableEq V]
    (U : Finset V) {a b : V} (hab : a ≠ b) :
    (U.filter fun v => v ∈ s(a, b)).card = 1 ↔
      (a ∈ U ∧ b ∉ U) ∨ (b ∈ U ∧ a ∉ U) := by
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · have hs : (U.filter fun v => v ∈ s(a, b)) = {a, b} := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.right
      · rintro (rfl | rfl) <;> simp [ha, hb]
    rw [hs]
    simp [ha, hb, hab]
  · have hs : (U.filter fun v => v ∈ s(a, b)) = {a} := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, rfl | rfl⟩
        · rfl
        · exact (hb hv).elim
      · rintro rfl
        exact ⟨ha, Or.inl rfl⟩
    rw [hs]
    simp [ha, hb]
  · have hs : (U.filter fun v => v ∈ s(a, b)) = {b} := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, rfl | rfl⟩
        · exact (ha hv).elim
        · rfl
      · rintro rfl
        exact ⟨hb, Or.inr rfl⟩
    rw [hs]
    simp [ha, hb]
  · have hs : (U.filter fun v => v ∈ s(a, b)) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.notMem_empty, iff_false]
      rintro ⟨hv, rfl | rfl⟩
      · exact ha hv
      · exact hb hv
    rw [hs]
    simp [ha, hb]

/-- Every edge between partition parts is counted once at each end. -/
private theorem sum_part_cuts {V E I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (ends : E → Sym2 V) (edges : Finset E) (part : V → I)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    (∑ i : I, (cut ends edges (Finset.univ.filter fun v => part v = i)).card) =
      2 * (edges.filter fun e => ¬ ((ends e).map part).IsDiag).card := by
  classical
  calc
    _ = ∑ i : I, ∑ e ∈ edges,
        if ((Finset.univ.filter fun v => part v = i).filter
            fun v => v ∈ ends e).card = 1 then 1 else 0 := by
      simp [cut, Finset.sum_boole]
    _ = ∑ e ∈ edges, ∑ i : I,
        if ((Finset.univ.filter fun v => part v = i).filter
            fun v => v ∈ ends e).card = 1 then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ edges, if ¬ ((ends e).map part).IsDiag then 2 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      have hd := loopless e he
      generalize h : ends e = z at *
      induction z using Sym2.inductionOn with
      | hf a b =>
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hd
        simp only [one_endpoint_iff _ hab, Finset.mem_filter, Finset.mem_univ, true_and,
          Sym2.map_mk, Sym2.mk_isDiag_iff]
        by_cases hp : part a = part b
        · simp [hp]
        · have hs : (Finset.univ.filter fun i =>
              (part a = i ∧ part b ≠ i) ∨ (part b = i ∧ part a ≠ i)) =
                {part a, part b} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (⟨ha, _⟩ | ⟨hb, _⟩)
              · exact Or.inl ha.symm
              · exact Or.inr hb.symm
            · rintro (rfl | rfl)
              · exact Or.inl ⟨rfl, Ne.symm hp⟩
              · exact Or.inr ⟨rfl, hp⟩
          simp [Finset.sum_boole, hs, hp]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const]
      simp [mul_comm]

/-- Four edges across every proper part imply the spanning-tree packing count. -/
private theorem partition_count_of_four_cuts {V E I : Type*}
    [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (ends : E → Sym2 V) (edges : Finset E) (part : V → I)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (four : ∀ i, 4 ≤ (cut ends edges (Finset.univ.filter fun v => part v = i)).card) :
    2 * Fintype.card I ≤ (edges.filter fun e => ¬ ((ends e).map part).IsDiag).card := by
  have bound : 4 * Fintype.card I ≤
      ∑ i : I, (cut ends edges (Finset.univ.filter fun v => part v = i)).card := by
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => four i)
  rw [sum_part_cuts ends edges part loopless] at bound
  omega

private theorem spanning_tree_partition_bound {V E I : Type*}
    [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (ends : E → Sym2 V) (edges : Finset E) (part : V → I)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (surj : Function.Surjective part)
    (four : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
      4 ≤ (cut ends edges U).card) :
    2 * (Fintype.card I - 1) ≤
      (edges.filter fun e => ¬ ((ends e).map part).IsDiag).card := by
  by_cases hn : Fintype.card I ≤ 1
  · have hzero : Fintype.card I - 1 = 0 := by omega
    simp [hzero]
  · have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have h := partition_count_of_four_cuts ends edges part loopless (fun i => by
      obtain ⟨v, hv⟩ := surj i
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨w, hw⟩ := surj j
      refine four _ ⟨v, by simp [hv]⟩ ?_
      intro heq
      have hm : w ∈ Finset.univ.filter (fun v => part v = i) := by simp [heq]
      exact hj (hw.symm.trans (Finset.mem_filter.mp hm).2))
    omega

/-- The nonloop edges after identifying vertices according to a map. -/
private def contractedEdges {V E W : Type*} [DecidableEq W]
    (ends : E → Sym2 V) (edges : Finset E) (f : V → W) : Finset E :=
  edges.filter fun e => ¬ ((ends e).map f).IsDiag

/-- A cut after contraction is the original cut of the inverse image. -/
private theorem cut_after_contraction {V E W : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq W]
    (ends : E → Sym2 V) (edges : Finset E) (f : V → W) (U : Finset W)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    cut (fun e => (ends e).map f) (contractedEdges ends edges f) U =
      cut ends edges (Finset.univ.filter fun v => f v ∈ U) := by
  ext e
  simp only [cut, contractedEdges, Finset.mem_filter]
  by_cases he : e ∈ edges
  · simp only [he, true_and]
    have hn := loopless e he
    generalize ends e = z at hn ⊢
    induction z using Sym2.inductionOn with
    | hf a b =>
      have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using hn
      simp only [one_endpoint_iff _ hab, Finset.mem_filter,
        Finset.mem_univ, true_and, Sym2.map_mk, Sym2.mk_isDiag_iff]
      by_cases h : f a = f b
      · simp [h]
      · exact (and_iff_right h).trans (one_endpoint_iff U h)
  · simp [he]

/-- Contracting and dropping loops preserves any forbidden cut cardinalities. -/
private theorem forbidden_cuts_after_contraction {V E W : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq W]
    (ends : E → Sym2 V) (edges : Finset E) (f : V → W)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (forbidden : ∀ U : Finset V,
      (cut ends edges U).card ≠ 1 ∧ (cut ends edges U).card ≠ 3)
    (U : Finset W) :
    (cut (fun e => (ends e).map f) (contractedEdges ends edges f) U).card ≠ 1 ∧
    (cut (fun e => (ends e).map f) (contractedEdges ends edges f) U).card ≠ 3 := by
  rw [cut_after_contraction ends edges f U loopless]
  exact forbidden _

/-- Keep each vertex in U and identify all vertices outside U with one boundary vertex. -/
private def contractSide {V : Type*} [DecidableEq V] (U : Finset V) (v : V) :
    Option {w : V // w ∈ U} :=
  if hv : v ∈ U then some ⟨v, hv⟩ else none

private theorem contractSide_eq_some {V : Type*} [DecidableEq V]
    (U : Finset V) (v : {w : V // w ∈ U}) (w : V) :
    contractSide U w = some v ↔ w = v.val := by
  by_cases hw : w ∈ U
  · simp [contractSide, hw, Subtype.ext_iff]
  · have hne : w ≠ v.val := fun h => hw (h ▸ v.property)
    simp [contractSide, hw, hne]

private theorem cut_singleton {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (v : V)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    cut ends edges {v} = edges.filter (fun e => v ∈ ends e) := by
  ext e
  simp only [cut, Finset.mem_filter]
  by_cases he : e ∈ edges
  · simp only [he, true_and]
    have hn := loopless e he
    generalize ends e = z at hn ⊢
    induction z using Sym2.inductionOn with
    | hf a b =>
      have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using hn
      rw [one_endpoint_iff _ hab]
      simp only [Finset.mem_singleton, Sym2.mem_iff]
      constructor
      · rintro (⟨ha, _⟩ | ⟨hb, _⟩)
        · exact Or.inl ha.symm
        · exact Or.inr hb.symm
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, hab.symm⟩
        · exact Or.inr ⟨rfl, hab⟩
  · simp [he]

/-- At each retained vertex the contraction keeps exactly the original incident edges. -/
private theorem incident_after_contractSide {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (v : {w : V // w ∈ U}) (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    (contractedEdges ends edges (contractSide U)).filter
        (fun e => some v ∈ (ends e).map (contractSide U)) =
      edges.filter (fun e => v.val ∈ ends e) := by
  ext e
  simp only [contractedEdges, Finset.mem_filter, Sym2.mem_map, contractSide_eq_some,
    exists_eq_right]
  constructor
  · exact fun ⟨⟨he, _⟩, hv⟩ => ⟨he, hv⟩
  · rintro ⟨he, hv⟩
    refine ⟨⟨he, ?_⟩, hv⟩
    have hn := loopless e he
    generalize ends e = z at hn hv ⊢
    induction z using Sym2.inductionOn with
    | hf a b =>
      simp only [Sym2.mem_iff] at hv
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hn ⊢
      rcases hv with ha | hb
      · intro hh
        have hsome : contractSide U a = some v := (contractSide_eq_some U v a).mpr ha.symm
        exact hn (ha.symm.trans ((contractSide_eq_some U v b).mp (hh.symm.trans hsome)).symm)
      · intro hh
        have hsome : contractSide U b = some v := (contractSide_eq_some U v b).mpr hb.symm
        exact hn (((contractSide_eq_some U v a).mp (hh.trans hsome)).trans hb)

/-- The boundary vertex has one incident edge for every original edge crossing U. -/
private theorem boundary_after_contractSide {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    (contractedEdges ends edges (contractSide U)).filter
        (fun e => none ∈ (ends e).map (contractSide U)) =
      cut ends edges Uᶜ := by
  have hs := cut_singleton (fun e => (ends e).map (contractSide U))
    (contractedEdges ends edges (contractSide U)) none
    (fun e he => (Finset.mem_filter.mp he).2)
  rw [← hs]
  rw [cut_after_contraction ends edges (contractSide U) {none} loopless]
  congr 1
  ext v
  by_cases hv : v ∈ U <;> simp [contractSide, hv]

private theorem mem_contractedSide {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) (e : E) :
    e ∈ contractedEdges ends edges (contractSide U) ↔
      e ∈ edges ∧ ∃ v ∈ U, v ∈ ends e := by
  simp only [contractedEdges, Finset.mem_filter]
  by_cases he : e ∈ edges
  · simp only [he, true_and]
    have hn := loopless e he
    generalize ends e = z at hn ⊢
    induction z using Sym2.inductionOn with
    | hf a b =>
      have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using hn
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
      have hmem : (∃ v ∈ U, v ∈ s(a, b)) ↔ a ∈ U ∨ b ∈ U := by
        simp only [Sym2.mem_iff]
        constructor
        · rintro ⟨v, hv, rfl | rfl⟩
          · exact Or.inl hv
          · exact Or.inr hv
        · rintro (ha | hb)
          · exact ⟨a, ha, Or.inl rfl⟩
          · exact ⟨b, hb, Or.inr rfl⟩
      rw [hmem]
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
        simp [contractSide, ha, hb, hab, Subtype.ext_iff]
  · simp [he]

private theorem contractedSides_inter {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag) :
    contractedEdges ends edges (contractSide U) ∩
      contractedEdges ends edges (contractSide Uᶜ) = cut ends edges U := by
  ext e
  simp only [Finset.mem_inter, mem_contractedSide ends edges _ loopless,
    cut, Finset.mem_filter, Finset.mem_compl]
  by_cases he : e ∈ edges
  · simp only [he, true_and]
    have hn := loopless e he
    generalize ends e = z at hn ⊢
    induction z using Sym2.inductionOn with
    | hf a b =>
      have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using hn
      rw [one_endpoint_iff _ hab]
      simp only [Sym2.mem_iff]
      constructor
      · rintro ⟨⟨_, h₁, rfl | rfl⟩, ⟨_, h₂, rfl | rfl⟩⟩
        · exact (h₂ h₁).elim
        · exact Or.inl ⟨h₁, h₂⟩
        · exact Or.inr ⟨h₁, h₂⟩
        · exact (h₂ h₁).elim
      · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
        · exact ⟨⟨a, ha, Or.inl rfl⟩, ⟨b, hb, Or.inr rfl⟩⟩
        · exact ⟨⟨b, hb, Or.inr rfl⟩, ⟨a, ha, Or.inl rfl⟩⟩
  · simp [he]

private theorem glue_contractedSides {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (separator : cut ends edges U = ∅ ∨ ∃ e f : E, e ≠ f ∧ cut ends edges U = {e, f})
    (hl hr : E → Label)
    (hl_ne : ∀ i ∈ contractedEdges ends edges (contractSide U), hl i ≠ 0)
    (hr_ne : ∀ i ∈ contractedEdges ends edges (contractSide Uᶜ), hr i ≠ 0)
    (hl_parity : ∀ v, ∑ i ∈ (contractedEdges ends edges (contractSide U)).filter
        (fun i => v ∈ (ends i).map (contractSide U)), hl i = 0)
    (hr_parity : ∀ v, ∑ i ∈ (contractedEdges ends edges (contractSide Uᶜ)).filter
        (fun i => v ∈ (ends i).map (contractSide Uᶜ)), hr i = 0) :
    ∃ h : E → Label, (∀ i ∈ edges, h i ≠ 0) ∧
      ∀ v, ∑ i ∈ edges.filter (fun i => v ∈ ends i), h i = 0 := by
  classical
  have symmetry : cut ends edges Uᶜ = cut ends edges U := by
    rw [← contractedSides_inter ends edges Uᶜ loopless,
      ← contractedSides_inter ends edges U loopless, compl_compl, Finset.inter_comm]
  let L := contractedEdges ends edges (contractSide U)
  let R := contractedEdges ends edges (contractSide Uᶜ)
  let incident := fun v : V => edges.filter (fun i => v ∈ ends i)
  have overlap : L ∩ R = cut ends edges U := contractedSides_inter ends edges U loopless
  have localParity (v : V) :
      (incident v ⊆ L ∧ ∑ i ∈ incident v, hl i = 0) ∨
      (incident v ⊆ R ∧ ∑ i ∈ incident v, hr i = 0) := by
    by_cases hv : v ∈ U
    · have hv' := hl_parity (some ⟨v, hv⟩)
      rw [incident_after_contractSide ends edges U ⟨v, hv⟩ loopless] at hv'
      exact Or.inl ⟨fun i hi => (mem_contractedSide ends edges U loopless i).mpr
        ⟨(Finset.mem_filter.mp hi).1, v, hv, (Finset.mem_filter.mp hi).2⟩, hv'⟩
    · have hvc : v ∈ Uᶜ := Finset.mem_compl.mpr hv
      have hv' := hr_parity (some ⟨v, hvc⟩)
      rw [incident_after_contractSide ends edges Uᶜ ⟨v, hvc⟩ loopless] at hv'
      exact Or.inr ⟨fun i hi => (mem_contractedSide ends edges Uᶜ loopless i).mpr
        ⟨(Finset.mem_filter.mp hi).1, v, hvc, (Finset.mem_filter.mp hi).2⟩, hv'⟩
  have merged : ∃ h : E → Label, (∀ i ∈ L ∪ R, h i ≠ 0) ∧
      ∀ v, ∑ i ∈ incident v, h i = 0 := by
    rcases separator with hempty | ⟨e, f, hef, hpair⟩
    · apply glue_aligned L R incident hl hr hl_ne hr_ne _ localParity
      intro i hi
      rw [overlap, hempty] at hi
      exact (Finset.notMem_empty i hi).elim
    · have hl_cut := hl_parity none
      rw [boundary_after_contractSide ends edges U loopless, symmetry, hpair,
        Finset.sum_insert (by simpa using hef), Finset.sum_singleton] at hl_cut
      have hr_cut := hr_parity none
      rw [boundary_after_contractSide ends edges Uᶜ loopless, compl_compl, hpair,
        Finset.sum_insert (by simpa using hef), Finset.sum_singleton] at hr_cut
      exact glue_two_edges L R e f incident (overlap.trans hpair)
        hl hr hl_ne hr_ne hl_cut hr_cut localParity
  obtain ⟨h, hn, hp⟩ := merged
  refine ⟨h, ?_, hp⟩
  intro i hi
  apply hn
  obtain ⟨v, hv⟩ : ∃ v, v ∈ ends i := by
    induction ends i using Sym2.inductionOn with
    | hf a b => exact ⟨a, by simp⟩
  apply Finset.mem_union.mpr
  by_cases hu : v ∈ U
  · exact Or.inl ((mem_contractedSide ends edges U loopless i).mpr ⟨hi, v, hu, hv⟩)
  · exact Or.inr ((mem_contractedSide ends edges Uᶜ loopless i).mpr
      ⟨hi, v, Finset.mem_compl.mpr hu, hv⟩)

private theorem label_add_self (x : Label) : x + x = 0 :=
  (by decide +kernel : ∀ x : Label, x + x = 0) x

/-- Restore the two incident edges of a suppressed vertex. The reduced parity
sum includes the replacement edge exactly when its endpoints differ. -/
private theorem restore_degree_two {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (v a b : V) (e f : E)
    (hev : ends e = s(v, a)) (hfv : ends f = s(v, b))
    (hea : e ∈ edges) (hfa : f ∈ edges) (hef : e ≠ f)
    (hva : v ≠ a) (hvb : v ≠ b)
    (h : E → Label) (value : Label) (value_ne : value ≠ 0)
    (nonzero : ∀ i ∈ (edges.erase e).erase f, h i ≠ 0)
    (parity : ∀ w : V,
      (∑ i ∈ ((edges.erase e).erase f).filter (fun i => w ∈ ends i), h i) +
        (if (w = a ∧ w ≠ b) ∨ (w = b ∧ w ≠ a) then value else 0) = 0) :
    ∃ h' : E → Label, (∀ i ∈ edges, h' i ≠ 0) ∧
      ∀ w, ∑ i ∈ edges.filter (fun i => w ∈ ends i), h' i = 0 := by
  let h' : E → Label := fun i => if i = e ∨ i = f then value else h i
  refine ⟨h', ?_, ?_⟩
  · intro i hi
    by_cases hif : i = e ∨ i = f
    · simpa [h', hif] using value_ne
    · simpa [h', hif] using nonzero i
        (Finset.mem_erase.mpr ⟨fun h => hif (Or.inr h),
          Finset.mem_erase.mpr ⟨fun h => hif (Or.inl h), hi⟩⟩)
  · intro w
    let S := edges.filter (fun i => w ∈ ends i)
    have hS : (S.erase e).erase f = ((edges.erase e).erase f).filter (fun i => w ∈ ends i) := by
      ext i
      simp only [S, Finset.mem_erase, Finset.mem_filter]
      tauto
    have insertContribution (s : Finset E) (i : E) :
        (∑ j ∈ s, h' j) = (∑ j ∈ s.erase i, h' j) + if i ∈ s then h' i else 0 := by
      by_cases hi : i ∈ s
      · rw [if_pos hi, Finset.sum_erase_add _ _ hi]
      · simp [hi]
    change (∑ i ∈ S, h' i) = 0
    rw [insertContribution S e, insertContribution (S.erase e) f, hS]
    have same : (∑ i ∈ ((edges.erase e).erase f).filter (fun i => w ∈ ends i), h' i) =
        ∑ i ∈ ((edges.erase e).erase f).filter (fun i => w ∈ ends i), h i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_erase] at hi
      simp [h', hi.1.1, hi.1.2.1]
    rw [same]
    have heS : e ∈ S ↔ w = v ∨ w = a := by simp [S, hea, hev, Sym2.mem_iff]
    have hfS : f ∈ S.erase e ↔ w = v ∨ w = b := by
      simp [S, hfa, hfv, hef.symm, Sym2.mem_iff]
    simp only [heS, hfS, h', true_or, if_true, or_true]
    rw [add_assoc]
    have hpair : (if w = v ∨ w = b then value else 0) +
        (if w = v ∨ w = a then value else 0) =
          if (w = a ∧ w ≠ b) ∨ (w = b ∧ w ≠ a) then value else 0 := by
      by_cases hw : w = v
      · subst w
        simp [hva, hvb, label_add_self]
      · by_cases ha : w = a
        · rw [if_pos (Or.inr ha)]
          by_cases hb : w = b
          · rw [if_pos (Or.inr hb), if_neg (by tauto), label_add_self]
          · rw [if_neg (by tauto), if_pos (Or.inl ⟨ha, hb⟩), zero_add]
        · rw [if_neg (by tauto : ¬ (w = v ∨ w = a))]
          by_cases hb : w = b
          · rw [if_pos (Or.inr hb), if_pos (Or.inr ⟨hb, ha⟩), add_zero]
          · rw [if_neg (by tauto), if_neg (by tauto), zero_add]
    rw [hpair]
    exact parity w

/-- The vertex map that identifies a degree-two vertex with one of its neighbors. -/
private def identifyVertex {V : Type*} [DecidableEq V] (v a w : V) : V :=
  if w = v then a else w

private theorem restore_after_identification {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (v a b : V) (e f : E)
    (hev : ends e = s(v, a)) (hfv : ends f = s(v, b))
    (hea : e ∈ edges) (hfa : f ∈ edges) (hef : e ≠ f)
    (hva : v ≠ a) (hvb : v ≠ b)
    (loopless : ∀ i ∈ edges, ¬ (ends i).IsDiag)
    (onlyTwo : ∀ i ∈ edges, v ∈ ends i → i = e ∨ i = f)
    (h : E → Label)
    (nonzero : ∀ i ∈ contractedEdges ends edges (identifyVertex v a), h i ≠ 0)
    (parity : ∀ w,
      ∑ i ∈ (contractedEdges ends edges (identifyVertex v a)).filter
        (fun i => w ∈ (ends i).map (identifyVertex v a)), h i = 0) :
    ∃ h' : E → Label, (∀ i ∈ edges, h' i ≠ 0) ∧
      ∀ w, ∑ i ∈ edges.filter (fun i => w ∈ ends i), h' i = 0 := by
  let base := (edges.erase e).erase f
  let k := identifyVertex v a
  let contracted := contractedEdges ends edges k
  have fixed (i : E) (hi : i ∈ base) : (ends i).map k = ends i := by
    have hm := Finset.mem_erase.mp hi
    have hm' := Finset.mem_erase.mp hm.2
    have hmapped : (ends i).map k = (ends i).map id := by
      apply Sym2.map_congr
      intro w hw
      have hne : w ≠ v := by
        intro h
        subst w
        exact (onlyTwo i hm'.2 hw).elim hm'.1 hm.1
      simp [k, identifyVertex, hne]
    simpa [Sym2.map_id] using hmapped
  have atE : (ends e).map k = s(a, a) := by
    rw [hev, Sym2.map_mk]
    simp [k, identifyVertex, hva.symm]
  have atF : (ends f).map k = s(a, b) := by
    rw [hfv, Sym2.map_mk]
    simp [k, identifyVertex, hvb.symm]
  have reduced : contracted = if a = b then base else insert f base := by
    ext i
    simp only [contracted, contractedEdges, Finset.mem_filter]
    by_cases hie : i = e
    · subst i
      by_cases h : a = b <;> simp [h, base, atE, hef]
    · by_cases hif : i = f
      · subst i
        by_cases h : a = b <;> simp [h, base, atF, hfa]
      · by_cases hi : i ∈ edges
        · have hb : i ∈ base := by simp [base, hie, hif, hi]
          simp [fixed i hb, loopless i hi, hi]
          split <;> simp [hb, hif]
        · by_cases h : a = b <;> simp [h, base, hi, hif]
  let value : Label := if a = b then (1, 0) else h f
  have hvalue : value ≠ 0 := by
    by_cases hEq : a = b
    · simp [value, hEq, Prod.ext_iff]
    · have hmem : f ∈ contracted := by rw [reduced, if_neg hEq]; simp
      simpa [value, hEq] using nonzero f hmem
  apply restore_degree_two ends edges v a b e f hev hfv hea hfa hef hva hvb h value hvalue
  · intro i hi
    apply nonzero i
    change i ∈ contracted
    rw [reduced]
    split <;> simp [show i ∈ base from hi]
  · intro w
    have parity' := parity w
    change (∑ i ∈ contracted.filter (fun i => w ∈ (ends i).map k), h i) = 0 at parity'
    have hbase : base.filter (fun i => w ∈ (ends i).map k) =
        base.filter (fun i => w ∈ ends i) := by
      ext i
      simp only [Finset.mem_filter]
      by_cases hi : i ∈ base <;> simp [hi, fixed]
    change (∑ i ∈ base.filter (fun i => w ∈ ends i), h i) + _ = 0
    rw [reduced] at parity'
    by_cases hEq : a = b
    · rw [if_pos hEq, hbase] at parity'
      simpa [hEq] using parity'
    · have hf : f ∉ base := by simp [base]
      rw [if_neg hEq, Finset.sum_filter, Finset.sum_insert hf, ← Finset.sum_filter,
        hbase, atF, add_comm] at parity'
      have hxor : (w = a ∨ w = b) ↔ (w = a ∧ w ≠ b) ∨ (w = b ∧ w ≠ a) := by
        constructor
        · rintro (ha | hb)
          · exact Or.inl ⟨ha, fun hb => hEq (ha.symm.trans hb)⟩
          · exact Or.inr ⟨hb, fun ha => hEq (ha.symm.trans hb)⟩
        · tauto
      simpa only [value, if_neg hEq, Sym2.mem_iff, hxor] using parity'

private theorem contracted_lt_of_identified_edge {V E W : Type*} [DecidableEq W]
    (ends : E → Sym2 V) (edges : Finset E) (k : V → W)
    (e : E) (he : e ∈ edges) (hdiag : ((ends e).map k).IsDiag) :
    (contractedEdges ends edges k).card < edges.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro hEq
  have hm : e ∈ contractedEdges ends edges k := by rwa [hEq]
  exact (Finset.mem_filter.mp hm).2 hdiag

private theorem contractSide_lt_of_small_boundary {V E : Type*}
    [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ i ∈ edges, ¬ (ends i).IsDiag)
    (degree : ∀ v, (edges.filter (fun i => v ∈ ends i)).Nonempty →
      3 ≤ (edges.filter (fun i => v ∈ ends i)).card)
    (hne : (cut ends edges Uᶜ).Nonempty) (hsmall : (cut ends edges Uᶜ).card ≤ 2) :
    (contractedEdges ends edges (contractSide U)).card < edges.card := by
  let L := contractedEdges ends edges (contractSide U)
  have hL : L ⊆ edges := Finset.filter_subset _ _
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hL, ?_⟩
  intro hEq
  have boundary := boundary_after_contractSide ends edges U loopless
  obtain ⟨e, he⟩ := hne
  rw [← boundary] at he
  obtain ⟨heL, heNone⟩ := Finset.mem_filter.mp he
  obtain ⟨v, hve, hvNone⟩ := Sym2.mem_map.mp heNone
  have incident : (edges.filter (fun i => v ∈ ends i)).Nonempty :=
    ⟨e, Finset.mem_filter.mpr ⟨hL heL, hve⟩⟩
  have subset : edges.filter (fun i => v ∈ ends i) ⊆ cut ends edges Uᶜ := by
    intro i hi
    obtain ⟨hiE, hvi⟩ := Finset.mem_filter.mp hi
    rw [← boundary]
    apply Finset.mem_filter.mpr
    exact ⟨by rwa [hEq], Sym2.mem_map.mpr ⟨v, hvi, hvNone⟩⟩
  have hcount := Finset.card_le_card subset
  have hdeg := degree v incident
  omega

/-- With small positive degrees removed, both sides of a two-edge cut have
an internal edge that disappears from the opposite contraction. -/
private theorem contractedSides_lt_of_two_cut {V E : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ i ∈ edges, ¬ (ends i).IsDiag)
    (degree : ∀ v, (edges.filter (fun i => v ∈ ends i)).Nonempty →
      3 ≤ (edges.filter (fun i => v ∈ ends i)).card)
    (hcut : (cut ends edges U).card = 2) :
    (contractedEdges ends edges (contractSide U)).card < edges.card ∧
      (contractedEdges ends edges (contractSide Uᶜ)).card < edges.card := by
  have symmetry : cut ends edges Uᶜ = cut ends edges U := by
    rw [← contractedSides_inter ends edges Uᶜ loopless,
      ← contractedSides_inter ends edges U loopless, compl_compl, Finset.inter_comm]
  have hcomp : (cut ends edges Uᶜ).card = 2 := by rw [symmetry, hcut]
  have hn : (cut ends edges U).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨contractSide_lt_of_small_boundary ends edges U loopless degree
      (Finset.card_pos.mp (by omega)) (by omega), ?_⟩
  apply contractSide_lt_of_small_boundary ends edges Uᶜ loopless degree
  · simpa only [compl_compl] using hn
  · exact (by rw [compl_compl]; exact hcut.le)

universe u

/-- It suffices to construct binary flows in graphs whose nonempty cuts have size at least four. -/
private theorem labeling_of_large_cut_base {E : Type*} [DecidableEq E]
    (base : ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (ends : E → Sym2 V) (edges : Finset E),
      (∀ e ∈ edges, ¬ (ends e).IsDiag) →
      (∀ U : Finset V, (cut ends edges U).Nonempty → 4 ≤ (cut ends edges U).card) →
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (ends : E → Sym2 V) (edges : Finset E),
      (∀ e ∈ edges, ¬ (ends e).IsDiag) →
      (∀ U : Finset V, (cut ends edges U).card ≠ 1 ∧ (cut ends edges U).card ≠ 3) →
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0 := by
  let P (n : ℕ) : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (ends : E → Sym2 V) (edges : Finset E), edges.card = n →
      (∀ e ∈ edges, ¬ (ends e).IsDiag) →
      (∀ U : Finset V, (cut ends edges U).card ≠ 1 ∧ (cut ends edges U).card ≠ 3) →
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0
  have step (n : ℕ) (ih : ∀ m < n, P m) : P n := by
    intro V _ _ ends edges hn loopless forbidden
    classical
    have recurse {W : Type u} [Fintype W] [DecidableEq W] (k : V → W)
        (smaller : (contractedEdges ends edges k).card < edges.card) :
        ∃ h : E → Label, (∀ e ∈ contractedEdges ends edges k, h e ≠ 0) ∧
          ∀ v, ∑ e ∈ (contractedEdges ends edges k).filter
            (fun e => v ∈ (ends e).map k), h e = 0 := by
      exact ih _ (by rwa [← hn]) W (fun e => (ends e).map k)
        (contractedEdges ends edges k) rfl (fun e he => (Finset.mem_filter.mp he).2)
        (fun U => forbidden_cuts_after_contraction ends edges k loopless forbidden U)
    by_cases htwo : ∃ v, (edges.filter (fun e => v ∈ ends e)).card = 2
    · obtain ⟨v, hv⟩ := htwo
      obtain ⟨e, f, hef, hpair⟩ := Finset.card_eq_two.mp hv
      have he : e ∈ edges.filter (fun i => v ∈ ends i) := by rw [hpair]; simp
      have hf : f ∈ edges.filter (fun i => v ∈ ends i) := by rw [hpair]; simp
      obtain ⟨heE, hev⟩ := Finset.mem_filter.mp he
      obtain ⟨hfE, hfv⟩ := Finset.mem_filter.mp hf
      obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hev
      obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hfv
      have hva : v ≠ a := by simpa only [ha, Sym2.mk_isDiag_iff] using loopless e heE
      have hvb : v ≠ b := by simpa only [hb, Sym2.mk_isDiag_iff] using loopless f hfE
      have onlyTwo (i : E) (hi : i ∈ edges) (hvi : v ∈ ends i) : i = e ∨ i = f := by
        have hm : i ∈ edges.filter (fun j => v ∈ ends j) := Finset.mem_filter.mpr ⟨hi, hvi⟩
        rwa [hpair, Finset.mem_insert, Finset.mem_singleton] at hm
      have smaller : (contractedEdges ends edges (identifyVertex v a)).card < edges.card := by
        apply contracted_lt_of_identified_edge ends edges _ e heE
        simp [ha, Sym2.map_mk, Sym2.mk_isDiag_iff, identifyVertex, hva.symm]
      obtain ⟨h, hz, hp⟩ := recurse (identifyVertex v a) smaller
      exact restore_after_identification ends edges v a b e f ha hb heE hfE hef
        hva hvb loopless onlyTwo h hz hp
    · have degree (v : V) (hpos : (edges.filter (fun i => v ∈ ends i)).Nonempty) :
          3 ≤ (edges.filter (fun i => v ∈ ends i)).card := by
        have h1 := (forbidden {v}).1
        rw [cut_singleton ends edges v loopless] at h1
        have h2 : (edges.filter (fun i => v ∈ ends i)).card ≠ 2 := fun h => htwo ⟨v, h⟩
        have hp := Finset.card_pos.mpr hpos
        omega
      by_cases hcut : ∃ U : Finset V, (cut ends edges U).card = 2
      · obtain ⟨U, hU⟩ := hcut
        obtain ⟨e, f, hef, hpair⟩ := Finset.card_eq_two.mp hU
        obtain ⟨smallerL, smallerR⟩ := contractedSides_lt_of_two_cut ends edges U loopless degree hU
        obtain ⟨hl, hln, hlp⟩ := recurse (contractSide U) smallerL
        obtain ⟨hr, hrn, hrp⟩ := recurse (contractSide Uᶜ) smallerR
        exact glue_contractedSides ends edges U loopless (Or.inr ⟨e, f, hef, hpair⟩)
          hl hr hln hrn hlp hrp
      · apply base V ends edges loopless
        intro U hU
        have hp := Finset.card_pos.mpr hU
        obtain ⟨h1, h3⟩ := forbidden U
        have h2 : (cut ends edges U).card ≠ 2 := fun h => hcut ⟨U, h⟩
        omega
  intro V _ _ ends edges
  have all : ∀ n, P n := fun n => Nat.strong_induction_on n step
  exact all edges.card V ends edges rfl

/-- The extra boundary vertex of an empty-cut contraction has no incident edges.
It can be mapped to any retained vertex without changing incidence on the surviving edges. -/
private theorem remove_isolated_boundary {W E : Type*} [DecidableEq W]
    (ends : E → Sym2 (Option W)) (edges : Finset E) (root : W)
    (isolated : ∀ i ∈ edges, none ∉ ends i)
    (h : E → Label)
    (parity : ∀ w : W, ∑ i ∈ edges.filter
      (fun i => w ∈ (ends i).map (fun x => x.getD root)), h i = 0) :
    ∀ v : Option W, ∑ i ∈ edges.filter (fun i => v ∈ ends i), h i = 0 := by
  intro v
  cases v with
  | none =>
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨he, hn⟩ := Finset.mem_filter.mp hi
    exact (isolated i he hn).elim
  | some w =>
    have same : edges.filter (fun i => w ∈ (ends i).map (fun x => x.getD root)) =
        edges.filter (fun i => some w ∈ ends i) := by
      ext i
      simp only [Finset.mem_filter]
      refine and_congr_right fun hi => ?_
      rw [Sym2.mem_map]
      constructor
      · rintro ⟨x, hx, hEq⟩
        cases x with
        | none => exact (isolated i hi hx).elim
        | some a =>
          change a = w at hEq
          simpa only [hEq] using hx
      · intro hx
        exact ⟨some w, hx, rfl⟩
    rw [← same]
    exact parity w

private theorem contract_without_boundary {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V) (root : U)
    (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (empty : cut ends edges Uᶜ = ∅) :
    let k := contractSide U
    let C := contractedEdges ends edges k
    (∀ i ∈ C, ¬ (((ends i).map k).map (fun x => x.getD root)).IsDiag) ∧
    (∀ h : E → Label,
      (∀ w : U, ∑ i ∈ C.filter (fun i => w ∈ ((ends i).map k).map
        (fun x => x.getD root)), h i = 0) →
      ∀ w : Option U, ∑ i ∈ C.filter (fun i => w ∈ (ends i).map k), h i = 0) := by
  dsimp only
  have isolated (i : E) (hi : i ∈ contractedEdges ends edges (contractSide U)) :
      none ∉ (ends i).map (contractSide U) := by
    intro hn
    have hm : i ∈ (contractedEdges ends edges (contractSide U)).filter
        (fun e => none ∈ (ends e).map (contractSide U)) := Finset.mem_filter.mpr ⟨hi, hn⟩
    rw [boundary_after_contractSide ends edges U loopless, empty] at hm
    exact Finset.notMem_empty i hm
  constructor
  · intro i hi
    have hnd := (Finset.mem_filter.mp hi).2
    have hn := isolated i hi
    generalize (ends i).map (contractSide U) = z at hnd hn ⊢
    induction z using Sym2.inductionOn with
    | hf a b =>
      cases a <;> cases b <;> simp_all [Sym2.mem_iff, Sym2.mk_isDiag_iff, Sym2.map_mk]
  · intro h hp
    exact remove_isolated_boundary _ _ root isolated h hp

/-- Empty cuts can be split until each surviving piece has at least four
edges across every nonempty proper vertex subset. -/
private theorem labeling_of_four_connected_base {E : Type*} [DecidableEq E]
    (base : ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (ends : E → Sym2 V) (edges : Finset E),
      (∀ e ∈ edges, ¬ (ends e).IsDiag) →
      (∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → 4 ≤ (cut ends edges U).card) →
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (ends : E → Sym2 V) (edges : Finset E),
      (∀ e ∈ edges, ¬ (ends e).IsDiag) →
      (∀ U : Finset V, (cut ends edges U).Nonempty → 4 ≤ (cut ends edges U).card) →
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0 := by
  let P (n : ℕ) : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (ends : E → Sym2 V) (edges : Finset E), Fintype.card V = n →
      (∀ e ∈ edges, ¬ (ends e).IsDiag) →
      (∀ U : Finset V, (cut ends edges U).Nonempty → 4 ≤ (cut ends edges U).card) →
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0
  have step (n : ℕ) (ih : ∀ m < n, P m) : P n := by
    intro V _ _ ends edges hn loopless large
    classical
    have recurse (U : Finset V) (root : U) (proper : U ≠ Finset.univ)
        (empty : cut ends edges Uᶜ = ∅) :
        ∃ h : E → Label, (∀ e ∈ contractedEdges ends edges (contractSide U), h e ≠ 0) ∧
          ∀ v, ∑ e ∈ (contractedEdges ends edges (contractSide U)).filter
            (fun e => v ∈ (ends e).map (contractSide U)), h e = 0 := by
      let C := contractedEdges ends edges (contractSide U)
      let projected := fun e => (ends e).map (contractSide U)
      let drop := fun x : Option U => x.getD root
      obtain ⟨hl, lift⟩ := contract_without_boundary ends edges U root loopless empty
      have unchanged : contractedEdges projected C drop = C :=
        Finset.filter_true_of_mem hl
      have smaller : Fintype.card U < n := by
        rw [Fintype.card_coe, ← hn, ← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, proper⟩)
      have big' (A : Finset U)
          (hA : (cut (fun e => (projected e).map drop) C A).Nonempty) :
          4 ≤ (cut (fun e => (projected e).map drop) C A).card := by
        have htrans := cut_after_contraction projected C drop A
          (fun e he => (Finset.mem_filter.mp he).2)
        rw [unchanged] at htrans
        rw [htrans] at hA ⊢
        rw [cut_after_contraction ends edges (contractSide U) _ loopless] at hA ⊢
        exact large _ hA
      obtain ⟨h, hne, hp⟩ := ih _ smaller U
        (fun e => (projected e).map drop) C rfl hl big'
      exact ⟨h, hne, lift h hp⟩
    by_cases split : ∃ U : Finset V, U.Nonempty ∧ U ≠ Finset.univ ∧ cut ends edges U = ∅
    · obtain ⟨U, hU, hproper, hempty⟩ := split
      have hc : Uᶜ.Nonempty := by
        by_contra! h
        have he : Uᶜ = ∅ := h
        exact hproper (by simpa using congrArg (fun s : Finset V => sᶜ) he)
      have hcproper : Uᶜ ≠ Finset.univ := by
        obtain ⟨a, ha⟩ := hU
        intro h
        exact (Finset.mem_compl.mp (show a ∈ Uᶜ by rw [h]; simp)) ha
      have symmetry : cut ends edges Uᶜ = cut ends edges U := by
        rw [← contractedSides_inter ends edges Uᶜ loopless,
          ← contractedSides_inter ends edges U loopless, compl_compl, Finset.inter_comm]
      obtain ⟨a, ha⟩ := hU
      obtain ⟨b, hb⟩ := hc
      obtain ⟨hl, hln, hlp⟩ := recurse U ⟨a, ha⟩ hproper (symmetry.trans hempty)
      obtain ⟨hr, hrn, hrp⟩ := recurse Uᶜ ⟨b, hb⟩ hcproper (by simpa only [compl_compl] using hempty)
      exact glue_contractedSides ends edges U loopless (Or.inl hempty) hl hr hln hrn hlp hrp
    · apply base V ends edges loopless
      intro U hU hproper
      apply large U
      by_contra! h
      exact split ⟨U, hU, hproper, h⟩
  have all : ∀ n, P n := fun n => Nat.strong_induction_on n step
  intro V _ _ ends edges
  exact all (Fintype.card V) V ends edges rfl

private def edgeStep {V E : Type*} (ends : E → Sym2 V) (T : Finset E) (x y : V) : Prop :=
  ∃ e ∈ T, ends e = s(x, y)

private def vertexBit {V : Type*} [DecidableEq V] (w x : V) : ZMod 2 :=
  if w = x then 1 else 0

private def edgeBit {E : Type*} [DecidableEq E] (e i : E) : ZMod 2 :=
  if i = e then 1 else 0

private theorem bit_add_self (x : ZMod 2) : x + x = 0 :=
  (by decide : ∀ x : ZMod 2, x + x = 0) x

private theorem edgeBit_boundary {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (e : E) (x y : V) (hxy : x ≠ y) (he : ends e = s(x, y)) (w : V) :
    (∑ i ∈ Finset.univ.filter (fun i => w ∈ ends i), edgeBit e i) =
      vertexBit w x + vertexBit w y := by
  simp only [edgeBit, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
    he, Sym2.mem_iff]
  by_cases hx : w = x <;> by_cases hy : w = y
  · exact (hxy (hx.symm.trans hy)).elim
  · simp [vertexBit, hx, hxy]
  · simp [vertexBit, hy, Ne.symm hxy]
  · simp [vertexBit, hx, hy]

private theorem walk_boundary {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (T : Finset E) (loopless : ∀ e ∈ T, ¬ (ends e).IsDiag)
    {x y : V} (reach : Relation.ReflTransGen (edgeStep ends T) x y) :
    ∃ h : E → ZMod 2, (∀ e ∉ T, h e = 0) ∧
      ∀ w, (∑ i ∈ Finset.univ.filter (fun i => w ∈ ends i), h i) =
        vertexBit w x + vertexBit w y := by
  induction reach with
  | refl => exact ⟨fun _ => 0, by simp, fun w => by simp [bit_add_self]⟩
  | @tail a b _ step ih =>
    obtain ⟨h, hn, hboundary⟩ := ih
    obtain ⟨e, heT, he⟩ := step
    have hab : a ≠ b := by simpa only [he, Sym2.mk_isDiag_iff] using loopless e heT
    refine ⟨fun i => h i + edgeBit e i, ?_, ?_⟩
    · intro i hi
      have hne : i ≠ e := fun hEq => hi (hEq.symm ▸ heT)
      simp [hn i hi, edgeBit, hne]
    · intro w
      rw [Finset.sum_add_distrib, hboundary, edgeBit_boundary ends e a b hab he]
      rw [← add_assoc, add_assoc (vertexBit w x), bit_add_self, add_zero]

/-- Adding an off-tree edge to a walk in the tree gives an even edge set,
with the walk counted modulo two to cancel any repeated traversals. -/
private theorem fundamental_cycle_of_reach {V E : Type*}
    [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (T : Finset E) (loopless : ∀ e ∈ T, ¬ (ends e).IsDiag)
    (connected : ∀ x y, Relation.ReflTransGen (edgeStep ends T) x y)
    (e : E) (heT : e ∉ T) (heLoop : ¬ (ends e).IsDiag) :
    ∃ C : Finset E, e ∈ C ∧ (∀ f ∈ C, f = e ∨ f ∈ T) ∧
      ∀ w, Even ((C.filter fun f => w ∈ ends f).card) := by
  obtain ⟨x, y, he⟩ : ∃ x y : V, ends e = s(x, y) := by
    induction ends e using Sym2.inductionOn with
    | hf x y => exact ⟨x, y, rfl⟩
  have hxy : x ≠ y := by simpa only [he, Sym2.mk_isDiag_iff] using heLoop
  obtain ⟨h, hzero, hboundary⟩ := walk_boundary ends T loopless (connected x y)
  let g : E → ZMod 2 := fun f => h f + edgeBit e f
  refine ⟨Finset.univ.filter (fun f => g f ≠ 0), ?_, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simp [g, hzero e heT, edgeBit]⟩
  · intro f hf
    by_contra! hbad
    exact (Finset.mem_filter.mp hf).2 (by simp [g, hzero f hbad.2, edgeBit, hbad.1])
  · intro w
    have hp : (∑ f ∈ Finset.univ.filter (fun f => w ∈ ends f), g f) = 0 := by
      change (∑ f ∈ Finset.univ.filter (fun f => w ∈ ends f), (h f + edgeBit e f)) = 0
      rw [Finset.sum_add_distrib, hboundary, edgeBit_boundary ends e x y hxy he, bit_add_self]
    simpa [Finset.filter_filter, and_comm] using (support_parity _ g).mp hp

/-- The base-case even cover only needs disjoint connected spanning edge sets. -/
private theorem even_cover_of_disjoint_connected {V E : Type*}
    [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (T : Fin 2 → Finset E)
    (loopless : ∀ e : E, ¬ (ends e).IsDiag)
    (disjoint : Disjoint (T 0) (T 1))
    (connected : ∀ i x y, Relation.ReflTransGen (edgeStep ends (T i)) x y) :
    ∃ D₁ D₂ : Finset E, (∀ v, Even (D₁.filter (fun e => v ∈ ends e)).card) ∧
        (∀ v, Even (D₂.filter (fun e => v ∈ ends e)).card) ∧
        ∀ e, e ∈ D₁ ∨ e ∈ D₂ := by
  classical
  have witnesses : ∀ i e, ∃ C : Finset E, e ∉ T i →
      e ∈ C ∧ (∀ f ∈ C, f = e ∨ f ∈ T i) ∧
      ∀ w, Even ((C.filter fun f => w ∈ ends f).card) := by
    intro i e
    by_cases he : e ∈ T i
    · exact ⟨∅, fun hn => (hn he).elim⟩
    · obtain ⟨C, hC⟩ := fundamental_cycle_of_reach ends (T i)
        (fun f _ => loopless f) (connected i) e he (loopless e)
      exact ⟨C, fun _ => hC⟩
  choose C hC using witnesses
  exact even_cover_of_fundamental_cycles ends T C disjoint
    (fun i e he => (hC i e he).1) (fun i e he => (hC i e he).2.1)
    (fun i e he => (hC i e he).2.2)

private theorem cut_eq_decide_map {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (loopless : ∀ i ∈ edges, ¬ (ends i).IsDiag) :
    cut ends edges U = edges.filter (fun i => ¬ ((ends i).map (fun v => decide (v ∈ U))).IsDiag) := by
  ext i
  simp only [cut, Finset.mem_filter]
  refine and_congr_right fun hi => ?_
  have hd := loopless i hi
  generalize ends i = z at hd ⊢
  induction z using Sym2.inductionOn with
  | hf a b =>
    have hab : a ≠ b := by simpa only [Sym2.mk_isDiag_iff] using hd
    rw [one_endpoint_iff _ hab]
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
      simp [Sym2.map_mk, Sym2.mk_isDiag_iff, ha, hb]

private theorem map_edge_filter {E : Type*} (edges : Finset E)
    (p : E → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun e : edges => p e.val)).map (Function.Embedding.subtype _) =
      edges.filter p := by
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨⟨j, hj⟩, hp, rfl⟩
    exact ⟨hj, hp⟩
  · rintro ⟨hi, hp⟩
    exact ⟨⟨i, hi⟩, hp, rfl⟩

/-- The upstream H2 conclusion follows from the partition-to-packing assertion. -/
private theorem alon_tarsi_h2_of_tree_packing
    (packing : ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
      (∀ (I : Type) [Fintype I] [DecidableEq I] (part : V → I), Function.Surjective part →
        2 * (Fintype.card I - 1) ≤
          (Finset.univ.filter fun e => ¬ ((ends e).map part).IsDiag).card) →
      ∃ T : Fin 2 → Finset E, Disjoint (T 0) (T 1) ∧
        ∀ i x y, Relation.ReflTransGen (edgeStep ends (T i)) x y) :
    ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (ends : E → Sym2 V), (∀ e, ¬ (ends e).IsDiag) →
      (∀ U : Finset V,
        let n := (Finset.univ.filter
          (fun e => ¬ ((ends e).map (fun v => decide (v ∈ U))).IsDiag)).card
        n ≠ 1 ∧ n ≠ 3) →
      ∃ D₁ D₂ : Finset E, (∀ v, Even (D₁.filter (fun e => v ∈ ends e)).card) ∧
        (∀ v, Even (D₂.filter (fun e => v ∈ ends e)).card) ∧
        ∀ e, e ∈ D₁ ∨ e ∈ D₂ := by
  intro V E _ _ _ _ ends loopless forbidden
  classical
  have base (W : Type) [Fintype W] [DecidableEq W]
      (ends' : E → Sym2 W) (edges : Finset E)
      (loopless' : ∀ e ∈ edges, ¬ (ends' e).IsDiag)
      (four : ∀ U : Finset W, U.Nonempty → U ≠ Finset.univ → 4 ≤ (cut ends' edges U).card) :
      ∃ h : E → Label, (∀ e ∈ edges, h e ≠ 0) ∧
        ∀ v, ∑ e ∈ edges.filter (fun e => v ∈ ends' e), h e = 0 := by
    let endsOn : edges → Sym2 W := fun e => ends' e.val
    have ndOn (e : edges) : ¬ (endsOn e).IsDiag := loopless' e.val e.property
    obtain ⟨T, hd, hc⟩ := packing W edges endsOn ndOn (fun I _ _ part surj => by
      have bound := spanning_tree_partition_bound ends' edges part loopless' surj four
      have hmap := map_edge_filter edges (fun e => ¬ ((ends' e).map part).IsDiag)
      rw [← hmap, Finset.card_map] at bound
      exact bound)
    obtain ⟨lab, hne, hsum⟩ := (even_cover_iff_labels endsOn).mp
      (even_cover_of_disjoint_connected endsOn T ndOn hd hc)
    let h : E → Label := fun e => if he : e ∈ edges then lab ⟨e, he⟩ else 0
    refine ⟨h, fun e he => ?_, fun w => ?_⟩
    · simpa [h, he] using hne ⟨e, he⟩
    · rw [← map_edge_filter edges (fun i => w ∈ ends' i)]
      rw [Finset.sum_subtype_map_embedding (f := lab) (fun i _ => by simp [h, i.property])]
      exact hsum w
  apply (even_cover_iff_labels ends).mpr
  obtain ⟨h, hne, hp⟩ := labeling_of_large_cut_base
    (labeling_of_four_connected_base base) V ends Finset.univ (fun e _ => loopless e)
    (fun U => by
      rw [cut_eq_decide_map ends Finset.univ U (fun e _ => loopless e)]
      exact forbidden U)
  exact ⟨h, fun e => hne e (Finset.mem_univ e), hp⟩

/-- The vertex classes generated by the edges in Y. -/
private def EdgeComponents {V E : Type*} (ends : E → Sym2 V) (Y : Finset E) :=
  Quotient (Relation.EqvGen.setoid (edgeStep ends Y))

/-- The partition bound gives the numerical inequality for the union of two
graphic matroids, using vertex count minus component count as the rank. -/
private theorem packing_rank_lower_bound {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (Y : Finset E)
    (partitions : ∀ (I : Type) [Fintype I] [DecidableEq I] (part : V → I),
      Function.Surjective part → 2 * (Fintype.card I - 1) ≤
        (Finset.univ.filter fun e => ¬ ((ends e).map part).IsDiag).card) :
    2 * (Fintype.card V - 1) ≤
      2 * (Fintype.card V - Nat.card (EdgeComponents ends Y)) +
        (Finset.univ \ Y).card := by
  classical
  let I := EdgeComponents ends Y
  let part : V → I := Quotient.mk _
  have surj : Function.Surjective part := Quotient.mk_surjective
  let : Fintype I := Fintype.ofSurjective part surj
  have inside (e : E) (he : e ∈ Y) : ((ends e).map part).IsDiag := by
    generalize h : ends e = z
    induction z using Sym2.inductionOn with
    | hf a b =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact Quotient.sound (Relation.EqvGen.rel a b ⟨e, he, h⟩)
  have subset : (Finset.univ.filter fun e => ¬ ((ends e).map part).IsDiag) ⊆
      Finset.univ \ Y := by
    intro e he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hy =>
      (Finset.mem_filter.mp he).2 (inside e hy)⟩
  have crossing := (partitions I part surj).trans (Finset.card_le_card subset)
  have hc := Fintype.card_le_of_surjective part surj
  change 2 * (Fintype.card V - 1) ≤
    2 * (Fintype.card V - Nat.card I) + (Finset.univ \ Y).card
  rw [Nat.card_eq_fintype_card]
  omega

/-- The two-base packing condition can be consumed through intersection with
the dual matroid, with no separate matroid-union construction. -/
private theorem disjoint_bases_of_dual_intersection {E : Type*} [Finite E] (M : Matroid E)
    (lower : ∀ X ⊆ M.E, M.eRank + M.eRank ≤ M.eRk X + M.eRk X + (M.E \ X).encard)
    (witness : ∃ I X : Set E, X ⊆ M.E ∧ M.Indep I ∧ M✶.Indep I ∧
      I.encard = M.eRk X + M✶.eRk (M.E \ X)) :
    ∃ B₁ B₂ : Set E, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ := by
  obtain ⟨I, X, hX, hI, hId, hcard⟩ := witness
  have dualRank := M.eRk_dual_add_eRank (M.E \ X) Set.sdiff_subset
  rw [Set.sdiff_sdiff_right_self, Set.inter_eq_right.mpr hX] at dualRank
  have upper : M.eRank + M.eRank ≤ I.encard + M.eRank := by
    calc
      _ ≤ M.eRk X + M.eRk X + (M.E \ X).encard := lower X hX
      _ = I.encard + M.eRank := by rw [add_assoc, ← dualRank, ← add_assoc, ← hcard]
  have hrank : M.eRank ≤ I.encard :=
    (ENat.add_le_add_iff_right ((Matroid.eRank_ne_top_iff M).mpr inferInstance)).mp upper
  have hB : M.IsBase I := hI.isBase_of_eRk_ge (Set.toFinite _) (by rwa [hI.eRk_eq_encard])
  obtain ⟨B, hB', hdis⟩ := (Matroid.dual_indep_iff_exists hI.subset_ground).mp hId
  exact ⟨I, B, hB, hB', hdis⟩

open scoped Matroid
open Set ENat

private theorem delete_rank_eq_of_notMem {E : Type*} (M : Matroid E) {e : E}
    {X : Set E} (h : e ∉ X) : (M ＼ {e}).eRk X = M.eRk X := by
  obtain ⟨I, hI⟩ := (M ＼ {e}).exists_isBasis' X
  have hI' := Matroid.delete_isBasis'_iff.mp hI
  rw [sdiff_singleton_eq_self h] at hI'
  rw [hI.eRk_eq_encard, hI'.eRk_eq_encard]

private theorem contract_rank_add_one {E : Type*} (M : Matroid E) {e : E}
    (he : M.IsNonloop e) (X : Set E) (hX : X ⊆ (M ／ {e}).E) :
    (M ／ {e}).eRk X + 1 = M.eRk (insert e X) := by
  obtain ⟨I, hI⟩ := (M ／ {e}).exists_isBasis X hX
  have hsingle : M.Indep ({e} : Set E) := Matroid.indep_singleton.mpr he
  have hJ := hsingle.union_isBasis_union_of_contract_isBasis hI
  have hnot : e ∉ I := by
    have hg := hI.indep.subset_ground
    rw [Matroid.contract_ground] at hg
    exact fun h => (hg h).2 (Set.mem_singleton e)
  rw [← Set.union_singleton, hJ.eRk_eq_encard, hI.eRk_eq_encard,
    Set.union_singleton, Set.encard_insert_of_notMem hnot, add_comm]

/-- The arithmetic rank interface used by the same-ground deletion–contraction proof. -/
private theorem intersection_rank_steps {E : Type*} (M : Matroid E) [M.RankFinite]
    {e : E} (he : M.IsNonloop e) {X Y : Set E}
    (hX : X ⊆ (M ／ {e}).E) (hY : e ∉ Y) :
    ((M ／ {e}).eRk X).toNat + 1 = (M.eRk (insert e X)).toNat ∧
    ((M ＼ {e}).eRk Y).toNat = (M.eRk Y).toNat := by
  have h := congrArg ENat.toNat (contract_rank_add_one M he X hX)
  have hfin : (M ／ {e}).eRk X ≠ ⊤ := Matroid.eRk_ne_top_iff.mpr
    ((M ／ {e}).isRkFinite_set X)
  rw [ENat.toNat_add hfin (show (1 : ℕ∞) ≠ ⊤ by simp)] at h
  exact ⟨by simpa using h,
    congrArg ENat.toNat (delete_rank_eq_of_notMem M hY)⟩

private theorem nat_le_of_rank_sums {a b c d : ℕ∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (h : a + b ≤ c + d) : a.toNat + b.toNat ≤ c.toNat + d.toNat := by
  have hn := ENat.toNat_le_toNat h (by simp [hc, hd])
  simpa only [ENat.toNat_add ha hb, ENat.toNat_add hc hd] using hn

private theorem intersection_rank_submod {E : Type*} (M : Matroid E) [M.RankFinite]
    (X Y : Set E) :
    (M.eRk (X ∩ Y)).toNat + (M.eRk (X ∪ Y)).toNat ≤
      (M.eRk X).toNat + (M.eRk Y).toNat := by
  have finiteRank (S : Set E) : M.eRk S ≠ ⊤ :=
    Matroid.eRk_ne_top_iff.mpr (M.isRkFinite_set S)
  exact nat_le_of_rank_sums (finiteRank _) (finiteRank _) (finiteRank _) (finiteRank _)
    (M.eRk_submod X Y)

private theorem common_indep_rank_bound {E : Type*} {M N : Matroid E}
    {I : Set E} (hM : M.Indep I) (hN : N.Indep I) (X : Set E) :
    I.encard ≤ M.eRk X + N.eRk (N.E \ X) := by
  calc
    I.encard = ((I ∩ X) ∪ (I \ X)).encard := by rw [inter_union_sdiff]
    _ ≤ (I ∩ X).encard + (I \ X).encard := Set.encard_union_le _ _
    _ ≤ M.eRk X + N.eRk (N.E \ X) := by
      have hleft := hM.subset (show I ∩ X ⊆ I from inter_subset_left)
      have hright := hN.subset (show I \ X ⊆ I from sdiff_subset)
      rw [← hleft.eRk_eq_encard, ← hright.eRk_eq_encard]
      exact add_le_add (M.eRk_mono inter_subset_right)
        (N.eRk_mono fun x hx => ⟨hN.subset_ground hx.1, hx.2⟩)

/-- If there is no shared nonloop, the partition into loops of the first
matroid and the remaining ground elements certifies the empty witness. -/
private theorem intersection_witness_of_no_common_nonloop {E : Type*}
    (M N : Matroid E) (hground : M.E = N.E)
    (hloop : ∀ e ∈ M.E, M.IsLoop e ∨ N.IsLoop e) :
    ∃ I X : Set E, X ⊆ M.E ∧ M.Indep I ∧ N.Indep I ∧
      I.encard = M.eRk X + N.eRk (N.E \ X) := by
  have hX : M.loops ⊆ M.E := M.closure_subset_ground _
  have hN : N.E \ M.loops ⊆ N.loops := by
    intro e he
    exact (hloop e (hground.symm ▸ he.1)).resolve_left he.2
  refine ⟨∅, M.loops, hX, M.empty_indep, N.empty_indep, ?_⟩
  rw [(Matroid.eRk_eq_zero_iff hX).mpr Subset.rfl,
    (Matroid.eRk_eq_zero_iff sdiff_subset).mpr hN]
  simp

/-- Submodularity uncrosses the deletion and contraction partitions. -/
private theorem intersection_uncross {E : Type*} (M N : Matroid E)
    [M.RankFinite] [N.RankFinite] {e : E} {C D : Set E}
    (heC : e ∉ C) (heD : e ∉ D) :
    (M.eRk (C ∩ D)).toNat + (N.eRk (N.E \ (C ∩ D))).toNat +
      ((M.eRk (insert e (C ∪ D))).toNat +
        (N.eRk (N.E \ insert e (C ∪ D))).toNat) ≤
    (M.eRk D).toNat + (N.eRk (N.E \ insert e D)).toNat +
      ((M.eRk (insert e C)).toNat + (N.eRk (N.E \ C)).toNat) := by
  have hM := intersection_rank_submod M (insert e C) D
  rw [insert_inter_of_notMem heD, insert_union] at hM
  have hN := intersection_rank_submod N (N.E \ C) (N.E \ insert e D)
  have hInter : (N.E \ C) ∩ (N.E \ insert e D) =
      N.E \ insert e (C ∪ D) := by
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_insert_iff, mem_union]
    tauto
  have hUnion : (N.E \ C) ∪ (N.E \ insert e D) =
      N.E \ (C ∩ D) := by
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_insert_iff, mem_union]
    by_cases h : x = e
    · subst x
      simp [heC]
    · simp only [h, false_or]
      tauto
  rw [hInter, hUnion] at hN
  omega

/-- Same-ground finite matroid intersection, by deletion and contraction.
The rank comparison follows Nelson's intersection argument. -/
private theorem finite_intersection_witness {E : Type*} [Finite E]
    (M N : Matroid E) (hground : M.E = N.E) :
    ∃ I X : Set E, X ⊆ M.E ∧ M.Indep I ∧ N.Indep I ∧
      I.encard = M.eRk X + N.eRk (N.E \ X) := by
  classical
  by_cases hloop : ∀ e ∈ M.E, M.IsLoop e ∨ N.IsLoop e
  · exact intersection_witness_of_no_common_nonloop M N hground hloop
  push Not at hloop
  obtain ⟨e, he, heM, heN⟩ := hloop
  have he' : e ∈ N.E := hground ▸ he
  have nm := (Matroid.not_isLoop_iff he).mp heM
  have nn := (Matroid.not_isLoop_iff he').mp heN
  have hdlt : (M ＼ {e}).E.ncard < M.E.ncard := by
    rw [Matroid.delete_ground]
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    exact ssubset_of_subset_of_ne sdiff_subset (fun h => (show e ∉ M.E \ {e} by simp) (h.symm ▸ he))
  have hclt : (M ／ {e}).E.ncard < M.E.ncard := by
    simpa only [Matroid.contract_ground, Matroid.delete_ground] using hdlt
  obtain ⟨Id, D, hD, hdM, hdN, hd⟩ :=
    finite_intersection_witness (M ＼ {e}) (N ＼ {e}) (by simp [hground])
  obtain ⟨Ic, C, hC, hcM, hcN, hc⟩ :=
    finite_intersection_witness (M ／ {e}) (N ／ {e}) (by simp [hground])
  have cM := nm.contractElem_indep_iff.mp hcM
  have cN := nn.contractElem_indep_iff.mp hcN
  have hCs : C ⊆ M.E \ {e} := by simpa only [Matroid.contract_ground] using hC
  have hDs : D ⊆ M.E \ {e} := by simpa only [Matroid.delete_ground] using hD
  have hCsub := hCs.trans sdiff_subset
  have hDsub := hDs.trans sdiff_subset
  have heC : e ∉ C := fun h => (hCs h).2 (mem_singleton e)
  have heD : e ∉ D := fun h => (hDs h).2 (mem_singleton e)
  have deleteCompl : (N ＼ {e}).E \ D = N.E \ insert e D := by
    ext x
    simp only [Matroid.delete_ground, mem_sdiff, mem_singleton_iff, mem_insert_iff]
    tauto
  have contractCompl : insert e ((N ／ {e}).E \ C) = N.E \ C := by
    ext x
    simp only [Matroid.contract_ground, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    by_cases h : x = e
    · subst x
      simp [he', heC]
    · simp [h]
  have finiteRank (P : Matroid E) (S : Set E) : P.eRk S ≠ ⊤ :=
    Matroid.eRk_ne_top_iff.mpr (P.isRkFinite_set S)
  have hdNat := congrArg ENat.toNat hd
  rw [ENat.toNat_add (finiteRank _ _) (finiteRank _ _), deleteCompl,
    delete_rank_eq_of_notMem M heD, delete_rank_eq_of_notMem N (by simp)] at hdNat
  have hcNat := congrArg ENat.toNat hc
  rw [ENat.toNat_add (finiteRank _ _) (finiteRank _ _)] at hcNat
  have hcRankM := (intersection_rank_steps M nm hC heC).1
  have hcRankN := (intersection_rank_steps N nn
    (show (N ／ {e}).E \ C ⊆ (N ／ {e}).E from sdiff_subset) heC).1
  rw [contractCompl] at hcRankN
  by_contra hn
  have strict (I X : Set E) (hX : X ⊆ M.E) (hiM : M.Indep I) (hiN : N.Indep I) :
      I.encard.toNat < (M.eRk X).toNat + (N.eRk (N.E \ X)).toNat := by
    have hle := common_indep_rank_bound hiM hiN X
    have hne : I.encard ≠ M.eRk X + N.eRk (N.E \ X) :=
      fun h => hn ⟨I, X, hX, hiM, hiN, h⟩
    have hfin : M.eRk X + N.eRk (N.E \ X) ≠ ⊤ :=
      by simp [finiteRank]
    have hI : I.encard ≠ ⊤ := encard_ne_top_iff.mpr (Set.toFinite _)
    have hlt := lt_of_le_of_ne (ENat.toNat_le_toNat hle hfin) (fun h => hne (by
      have hc := congrArg (fun n : ℕ => (n : ℕ∞)) h
      simpa only [ENat.natCast_toNat hI, ENat.natCast_toNat hfin] using hc))
    simpa only [ENat.toNat_add (finiteRank _ _) (finiteRank _ _)] using hlt
  have sd := strict Id (C ∩ D) (inter_subset_left.trans hCsub) hdM.of_delete hdN.of_delete
  have sc := strict (insert e Ic) (insert e (C ∪ D))
    (insert_subset he (union_subset hCsub hDsub)) cM.2 cN.2
  rw [encard_insert_of_notMem cM.1, ENat.toNat_add (encard_ne_top_iff.mpr (Set.toFinite _)) (by simp)] at sc
  simp only [ENat.toNat_one] at sc
  have hu := intersection_uncross M N heC heD
  omega
termination_by M.E.ncard

private theorem disjoint_bases_of_rank_lower_bound {E : Type*} [Finite E] (M : Matroid E)
    (lower : ∀ X ⊆ M.E, M.eRank + M.eRank ≤ M.eRk X + M.eRk X + (M.E \ X).encard) :
    ∃ B₁ B₂ : Set E, M.IsBase B₁ ∧ M.IsBase B₂ ∧ Disjoint B₁ B₂ := by
  apply disjoint_bases_of_dual_intersection M lower
  simpa using finite_intersection_witness M M✶ (by simp)

private noncomputable def vertexVector {V : Type*} [DecidableEq V] (x : V) : V → ℚ :=
  Pi.single x 1

private noncomputable def edgeVector {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (e : E) : V → ℚ :=
  vertexVector (ends e).out.1 - vertexVector (ends e).out.2

private theorem edgeVector_eq_or_neg {V E : Type*} [DecidableEq V]
    {ends : E → Sym2 V} {e : E} {x y : V} (h : ends e = s(x, y)) :
    edgeVector ends e = vertexVector x - vertexVector y ∨
      edgeVector ends e = -(vertexVector x - vertexVector y) := by
  have hp : s((ends e).out.1, (ends e).out.2) = s(x, y) := (ends e).out_eq.trans h
  rcases (Sym2.mk_eq_mk_iff (p := (ends e).out) (q := (x, y))).mp hp with he | he
  · exact Or.inl (by simp [edgeVector, he])
  · exact Or.inr (by simp [edgeVector, he])

/-- An incidence difference is in the edge span precisely when its endpoints
belong to the same component. Edge identities remain distinct in the family. -/
private theorem incidence_span_iff_component {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (Y : Finset E) (x y : V) :
    vertexVector x - vertexVector y ∈ Submodule.span ℚ (edgeVector ends '' (Y : Set E)) ↔
      (Quotient.mk _ x : EdgeComponents ends Y) = Quotient.mk _ y := by
  classical
  let S := Submodule.span ℚ (edgeVector ends '' (Y : Set E))
  let part : V → EdgeComponents ends Y := Quotient.mk _
  change vertexVector x - vertexVector y ∈ S ↔ part x = part y
  constructor
  · intro hm
    by_contra hxy
    let L : (V → ℚ) →ₗ[ℚ] ℚ :=
      ∑ v ∈ Finset.univ.filter (fun v => part v = part x), LinearMap.proj v
    have eval (z : V) : L (vertexVector z) = if part z = part x then 1 else 0 := by
      simp [L, vertexVector, Pi.single_apply, Finset.sum_ite_eq']
    have hker : S ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e, he, rfl⟩
      have hh : ends e = s((ends e).out.1, (ends e).out.2) := (ends e).out_eq.symm
      have hpart : part (ends e).out.1 = part (ends e).out.2 :=
        Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, hh⟩)
      simp [LinearMap.mem_ker, edgeVector, eval, hpart]
    have hz := LinearMap.mem_ker.mp (hker hm)
    simp [eval, Ne.symm hxy] at hz
  · intro h
    change (Quotient.mk _ x : EdgeComponents ends Y) = Quotient.mk _ y at h
    have hr : Relation.EqvGen (edgeStep ends Y) x y := Quotient.exact h
    clear h
    induction hr with
    | rel a b hab =>
      obtain ⟨e, he, hend⟩ := hab
      have hm : edgeVector ends e ∈ S := Submodule.subset_span ⟨e, he, rfl⟩
      rcases edgeVector_eq_or_neg hend with hpos | hneg
      · rwa [hpos] at hm
      · simpa [hneg] using S.neg_mem hm
    | refl a => simp
    | symm a b _ ih => simpa using S.neg_mem ih
    | trans a b c _ _ ih₁ ih₂ =>
      convert S.add_mem ih₁ ih₂ using 1
      abel

private theorem incidence_span_finrank {V E : Type*} [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (Y : Finset E) :
    Module.finrank ℚ (Submodule.span ℚ (edgeVector ends '' (Y : Set E))) =
      Fintype.card V - Nat.card (EdgeComponents ends Y) := by
  classical
  let C := EdgeComponents ends Y
  let part : V → C := Quotient.mk _
  obtain ⟨root, hr⟩ := (show Function.Surjective part from Quotient.mk_surjective).hasRightInverse
  let R := Set.range root
  let W := {v : V // v ∉ R}
  let b : W → V → ℚ := fun v => vertexVector v.val - vertexVector (root (part v.val))
  let restrict : (V → ℚ) →ₗ[ℚ] (W → ℚ) :=
    LinearMap.pi fun w => LinearMap.proj w.val
  have hb : LinearIndependent ℚ b := by
    apply LinearIndependent.of_comp restrict
    convert Pi.linearIndependent_single_one W ℚ using 1
    ext v w
    have hn : w.val ≠ root (part v.val) := fun h => w.property ⟨_, h.symm⟩
    have he : w.val = v.val ↔ w = v := Subtype.ext_iff.symm
    simp [restrict, b, vertexVector, Pi.single_apply, hn, he, eq_comm]
  have hspan : Submodule.span ℚ (Set.range b) =
      Submodule.span ℚ (edgeVector ends '' (Y : Set E)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨v, rfl⟩
      exact (incidence_span_iff_component ends Y _ _).mpr (hr (part v.val)).symm
    · let S := Submodule.span ℚ (Set.range b)
      have hd (v : V) : vertexVector v - vertexVector (root (part v)) ∈ S := by
        by_cases hv : v ∈ R
        · obtain ⟨c, rfl⟩ := hv
          simp [hr c]
        · exact Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
      apply Submodule.span_le.mpr
      rintro _ ⟨e, he, rfl⟩
      let x := (ends e).out.1
      let y := (ends e).out.2
      have hxy : part x = part y :=
        Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, he, (ends e).out_eq.symm⟩)
      change vertexVector x - vertexVector y ∈ S
      have hm := S.sub_mem (hd x) (hd y)
      rw [hxy] at hm
      convert hm using 1
      abel
  let : Fintype C := Fintype.ofSurjective part Quotient.mk_surjective
  let : Fintype R := Fintype.ofFinite R
  let : Fintype W := Fintype.ofFinite W
  have hcard : Fintype.card R = Fintype.card C :=
    Fintype.card_congr (Equiv.ofInjective root hr.injective).symm
  rw [← hspan, finrank_span_eq_card hb, Nat.card_eq_fintype_card]
  change Fintype.card {v : V // ¬v ∈ R} = _
  rw [Fintype.card_subtype_compl, hcard]

private theorem independent_family_finrank {E W : Type*} [Finite E]
    [AddCommGroup W] [Module ℚ W] {f : E → W} {I : Set E}
    (hI : LinearIndepOn ℚ f I) :
    Module.finrank ℚ (Submodule.span ℚ (f '' I)) = I.ncard := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hr : Set.range (fun i : I => f i) = f '' I := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
  rw [← hr, finrank_span_eq_card hI, Set.ncard_def, ← ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card, ENat.toNat_natCast]

private noncomputable def vectorFamilyMatroid {E W : Type*} [Finite E]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] (f : E → W) : Matroid E :=
  (IndepMatroid.ofFinite (Set.toFinite Set.univ) (LinearIndepOn ℚ f)
    (by simp) (by intro I J h hsub; exact h.mono hsub) (by
      intro I J hI hJ hlt
      by_contra! h
      have hspan : Submodule.span ℚ (f '' J) ≤ Submodule.span ℚ (f '' I) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨e, he, rfl⟩
        by_cases hei : e ∈ I
        · exact Submodule.subset_span ⟨e, hei, rfl⟩
        · by_contra hn
          exact h e he hei ((linearIndepOn_insert hei).mpr ⟨hI, hn⟩)
      have hd := Submodule.finrank_mono hspan
      rw [independent_family_finrank hI, independent_family_finrank hJ] at hd
      omega)
    (by intro I _; exact Set.subset_univ I)).matroid

private theorem vectorFamilyMatroid_rank {E W : Type*} [Finite E]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] (f : E → W) (X : Set E) :
    (vectorFamilyMatroid f).eRk X = (Module.finrank ℚ (Submodule.span ℚ (f '' X)) : ℕ∞) := by
  obtain ⟨I, hI⟩ := (vectorFamilyMatroid f).exists_isBasis' X
  have hIX := hI.subset
  have hl : LinearIndepOn ℚ f I := hI.indep
  have hs : Submodule.span ℚ (f '' X) = Submodule.span ℚ (f '' I) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_mono hIX))
    rintro _ ⟨e, he, rfl⟩
    by_cases hei : e ∈ I
    · exact Submodule.subset_span ⟨e, hei, rfl⟩
    · by_contra hn
      have hind : (vectorFamilyMatroid f).Indep (insert e I) :=
        (linearIndepOn_insert hei).mpr ⟨hl, hn⟩
      exact hei (hI.eq_of_subset_indep hind (subset_insert _ _) (insert_subset he hIX) ▸
        mem_insert e I)
  rw [hI.eRk_eq_encard, hs, independent_family_finrank hl, Set.Finite.cast_ncard_eq (Set.toFinite I)]

private theorem tree_packing_of_partitions (V E : Type)
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V)
    (partitions : ∀ (I : Type) [Fintype I] [DecidableEq I] (part : V → I),
      Function.Surjective part → 2 * (Fintype.card I - 1) ≤
        (Finset.univ.filter fun e => ¬ ((ends e).map part).IsDiag).card) :
    ∃ T : Fin 2 → Finset E, Disjoint (T 0) (T 1) ∧
      ∀ i x y, Relation.ReflTransGen (edgeStep ends (T i)) x y := by
  classical
  let M := vectorFamilyMatroid (edgeVector ends)
  let C := EdgeComponents ends (Finset.univ : Finset E)
  let part : V → C := Quotient.mk _
  have surj : Function.Surjective part := Quotient.mk_surjective
  let : Fintype C := Fintype.ofSurjective part surj
  have inside (e : E) : ((ends e).map part).IsDiag := by
    have hh := (ends e).out_eq
    have hhmap : (ends e).map part = s(part (ends e).out.1, part (ends e).out.2) :=
      congrArg (Sym2.map part) hh.symm
    rw [hhmap, Sym2.mk_isDiag_iff]
    exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, Finset.mem_univ _, hh.symm⟩)
  have hc : Fintype.card C ≤ 1 := by
    have h := partitions C part surj
    simp [inside] at h
    omega
  have : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hc
  have hRank : M.eRank = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
    rw [Matroid.eRank_def]
    change (vectorFamilyMatroid (edgeVector ends)).eRk Set.univ = _
    rw [vectorFamilyMatroid_rank, ← Finset.coe_univ, incidence_span_finrank,
      Nat.card_eq_fintype_card]
    congr 1
    by_cases h : Nonempty V
    · have : Nonempty C := ⟨part (Classical.choice h)⟩
      have hp : 0 < Fintype.card C := Fintype.card_pos
      change Fintype.card V - Fintype.card C = Fintype.card V - 1
      omega
    · have : IsEmpty V := not_nonempty_iff.mp h
      simp
  have hY (Y : Finset E) : M.eRk (Y : Set E) =
      ((Fintype.card V - Nat.card (EdgeComponents ends Y) : ℕ) : ℕ∞) := by
    exact (vectorFamilyMatroid_rank _ _).trans (congrArg (fun n : ℕ => (n : ℕ∞))
      (incidence_span_finrank ends Y))
  obtain ⟨B, D, hB, hD, hdis⟩ := disjoint_bases_of_rank_lower_bound M (by
    intro X _
    let Y := X.toFinset
    have hYX : (Y : Set E) = X := Set.coe_toFinset X
    have hg : M.E = Set.univ := rfl
    rw [hRank, ← hYX, hY, hg, ← Finset.coe_univ, ← Finset.coe_sdiff, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (show
      (Fintype.card V - 1) + (Fintype.card V - 1) ≤
        (Fintype.card V - Nat.card (EdgeComponents ends Y)) +
          (Fintype.card V - Nat.card (EdgeComponents ends Y)) + (Finset.univ \ Y).card by
      simpa only [two_mul] using packing_rank_lower_bound ends Y partitions))
  have connected (I : Set E) (hI : M.IsBase I) (x y : V) :
      Relation.ReflTransGen (edgeStep ends I.toFinset) x y := by
    have hr := hI.eRk_eq_eRank
    rw [← M.eRk_eq_eRank (Set.subset_univ M.E)] at hr
    change (vectorFamilyMatroid (edgeVector ends)).eRk I =
      (vectorFamilyMatroid (edgeVector ends)).eRk Set.univ at hr
    rw [vectorFamilyMatroid_rank, vectorFamilyMatroid_rank] at hr
    have hs := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (Set.image_mono (Set.subset_univ I))) (by exact_mod_cast hr)
    have hm := (incidence_span_iff_component ends Finset.univ x y).mpr
      (show part x = part y from Subsingleton.elim _ _)
    rw [Finset.coe_univ, ← hs, ← Set.coe_toFinset I] at hm
    have heq := (incidence_span_iff_component ends I.toFinset x y).mp hm
    have hr' : Relation.EqvGen (edgeStep ends I.toFinset) x y := Quotient.exact heq
    clear heq hm
    induction hr' with
    | rel a b h => exact Relation.ReflTransGen.single h
    | refl a => exact Relation.ReflTransGen.refl
    | symm a b _ ih =>
      have : Std.Symm (edgeStep ends I.toFinset) := ⟨by
        rintro u v ⟨e, he, hend⟩
        exact ⟨e, he, hend.trans Sym2.eq_swap⟩⟩
      exact Std.Symm.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨![B.toFinset, D.toFinset], ?_, ?_⟩
  · simpa [← Finset.disjoint_coe] using hdis
  · intro i
    fin_cases i
    · exact connected B hB
    · exact connected D hD

private theorem alon_tarsi_h2 : type_of% (alon_tarsi_h2_of_tree_packing
    (fun V E _ _ _ _ ends _ => tree_packing_of_partitions V E ends)) := alon_tarsi_h2_of_tree_packing
  (fun V E _ _ _ _ ends _ => tree_packing_of_partitions V E ends)

end OMA.AlonTarsi

theorem sub_H2 : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1.H2 :=
  by
    intro V E _ _ _ _ ends loopless forbidden
    apply OMA.AlonTarsi.alon_tarsi_h2 V E ends loopless
    intro U
    have transfer (n m : ℕ) (h : n = m) (hm : m ≠ 1 ∧ m ≠ 3) : n ≠ 1 ∧ n ≠ 3 := by
      rwa [h]
    refine transfer _ _ ?_ (forbidden U)
    apply congrArg Finset.card
    ext e
    simp only [Finset.mem_filter]
    rfl

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1.H2 :=
  OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1.main sub_H1 sub_H2
