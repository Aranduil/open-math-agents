import OMAReductions.R_opg_behzads_conjecture_R1_H2_R1
import Mathlib

-- Reduction opg-behzads-conjecture.R1.H2.R1.H1.R1 of step opg-behzads-conjecture.R1.H2.R1.H1
-- Credit: @para1lel

/-!
Total colourings paste over connected components. A bipartite component can keep its
edge colouring and use two fresh vertex colours. On every remaining component, the
edge colour classes are perfect matchings. Hence the component has even order and
every odd vertex set has at least one boundary edge of each colour, so its edge cut
has size at least the degree. The residual goals separate degrees up to five from
higher degrees.
-/

namespace OMA.R_opg_behzads_conjecture_R1_H2_R1_H1_R1

open SimpleGraph OMA.S_opg_behzads_conjecture

private theorem bipartite_total {V : Type} {G : SimpleGraph V} {d : ℕ}
    (vert : G.Coloring (Fin 2)) (edge : G.lineGraph.Coloring (Fin d)) :
    ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce := by
  refine ⟨fun v => Fin.natAdd d (vert v), fun e => Fin.castAdd 2 (edge e), ?_, ?_, ?_⟩
  · intro v w h eq
    exact vert.valid h (Fin.ext (by simpa using congrArg Fin.val eq))
  · intro e f hef hv eq
    exact edge.valid (lineGraph_adj_iff_exists.mpr ⟨hef, hv⟩)
      (Fin.ext (congrArg (fun c : Fin (d + 2) => c.val) eq))
  · intro e v _ eq
    have h := (edge e).isLt
    have hval := congrArg Fin.val eq
    simp at hval
    omega

private theorem color_matching {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (edge : G.lineGraph.Coloring (Fin d)) (c : Fin d) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ {v w} (h : M.Adj v w),
      edge ⟨s(v, w), G.mem_edgeSet.mpr (M.adj_sub h)⟩ = c := by
  classical
  let incident (v : V) (w : G.neighborSet v) : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr w.prop⟩
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := fun v w => ∃ h : G.Adj v w, edge ⟨s(v, w), G.mem_edgeSet.mpr h⟩ = c
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun v w ⟨h, hc⟩ => ⟨h.symm,
        (congrArg edge (Subtype.ext Sym2.eq_swap)).trans hc⟩⟩ }
  refine ⟨M, Subgraph.isPerfectMatching_iff.mpr fun v => ?_, fun h => h.2⟩
  have inj : Function.Injective (fun w : G.neighborSet v => edge (incident v w)) := by
    intro u w eq
    by_contra hn
    apply edge.valid (lineGraph_adj_iff_exists.mpr ⟨?_, v, Sym2.mem_mk_left _ _,
      Sym2.mem_mk_left _ _⟩) eq
    intro he
    exact hn (Subtype.ext (Sym2.congr_right.mp (congrArg Subtype.val he)))
  have surj : Function.Surjective (fun w : G.neighborSet v => edge (incident v w)) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj, by rw [G.card_neighborSet_eq_degree, hreg v, Fintype.card_fin]⟩).2
  obtain ⟨w, hw⟩ := surj c
  refine ⟨w, ⟨w.prop, hw⟩, ?_⟩
  rintro u ⟨hu, hcu⟩
  exact congrArg Subtype.val (inj (hcu.trans hw.symm) : (⟨u, hu⟩ : G.neighborSet v) = w)

private theorem matching_crosses {V : Type} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsPerfectMatching) (S : Finset V) (hS : Odd S.card) :
    ∃ v ∈ S, ∃ w ∉ S, M.Adj v w := by
  classical
  by_contra! hclosed
  have hm : (M.induce (S : Set V)).IsMatching := by
    intro v hv
    obtain ⟨w, hw, huniq⟩ := Subgraph.isPerfectMatching_iff.mp hM v
    have hmem : w ∈ S := by
      by_contra hn
      exact hclosed v hv w hn hw
    exact ⟨w, ⟨hv, hmem, hw⟩, fun u hu => huniq u hu.2.2⟩
  have he : Even S.card := by
    simpa using hm.even_card
  exact (Nat.not_even_iff_odd.mpr hS) he

open scoped Classical

private theorem class_one_constraints {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d)
    (edge : G.lineGraph.Coloring (Fin d)) :
    Even (Fintype.card V) ∧ (∀ S : Finset V, Odd S.card →
      d ≤ (G.edgeFinset.filter fun e => ∃ v ∈ S, ∃ w ∉ S, e = s(v, w)).card) := by
  classical
  choose M hM using color_matching G hreg edge
  refine ⟨(hM ⟨0, hd⟩).1.even_card, ?_⟩
  intro S hS
  have exists_edge (c : Fin d) : ∃ e : G.edgeSet,
      (∃ v ∈ S, ∃ w ∉ S, (e : Sym2 V) = s(v, w)) ∧ edge e = c := by
    obtain ⟨v, hv, w, hw, h⟩ := matching_crosses (hM c).1 S hS
    exact ⟨⟨s(v, w), G.mem_edgeSet.mpr ((M c).adj_sub h)⟩, ⟨v, hv, w, hw, rfl⟩, (hM c).2 h⟩
  choose e cut using exists_edge
  let toCut (c : Fin d) : ↥(G.edgeFinset.filter fun e => ∃ v ∈ S, ∃ w ∉ S, e = s(v, w)) :=
    ⟨e c, Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (e c).prop, (cut c).1⟩⟩
  have hinj : Function.Injective toCut := by
    intro i j he
    have hval : (toCut i).val = (toCut j).val := congrArg Subtype.val he
    have h : e i = e j := Subtype.ext hval
    exact ((cut i).2.symm.trans (congrArg edge h)).trans (cut j).2
  have hcard := Fintype.card_le_of_injective toCut hinj
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard

private theorem paste {V α : Type} (G : SimpleGraph V)
    (color : ∀ C : G.ConnectedComponent,
      ∃ (cv : C → α) (ce : C.toSimpleGraph.edgeSet → α), IsTotalColoring C.toSimpleGraph cv ce) :
    ∃ (cv : V → α) (ce : G.edgeSet → α), IsTotalColoring G cv ce := by
  classical
  choose cv ce valid using color
  let emb (C : G.ConnectedComponent) : C.toSimpleGraph ↪g G :=
    SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
  have inComp (v : V) : v ∈ (G.connectedComponentMk v).supp :=
    (ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have edgeLift (e : G.edgeSet) : ∃ (C : G.ConnectedComponent) (f : C.toSimpleGraph.edgeSet),
      (emb C).mapEdgeSet f = e := by
    obtain ⟨⟨v, w⟩, h⟩ := Sym2.mk_surjective e.val
    change s(v, w) = e.val at h
    have adj : G.Adj v w := G.mem_edgeSet.mp (h.symm ▸ e.prop)
    let C := G.connectedComponentMk v
    let v' : C := ⟨v, inComp v⟩
    let w' : C := ⟨w, C.mem_supp_of_adj_mem_supp (inComp v) adj⟩
    exact ⟨C, ⟨s(v', w'), C.toSimpleGraph.mem_edgeSet.mpr adj⟩, Subtype.ext h⟩
  choose comp lift lift_eq using edgeLift
  let vertex (v : V) := cv (G.connectedComponentMk v) ⟨v, inComp v⟩
  let edge (e : G.edgeSet) := ce (comp e) (lift e)
  have memLift (e : G.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
      ∃ w : comp e, w ∈ (lift e : Sym2 (comp e)) ∧ (w : V) = v := by
    have he := congrArg Subtype.val (lift_eq e)
    change Sym2.map Subtype.val (lift e).val = e.val at he
    exact Sym2.mem_map.mp (he.symm ▸ hv)
  have vertex_eq (C : G.ConnectedComponent) (v : C) : vertex v = cv C v := by
    obtain ⟨v, hv⟩ := v
    have h := (ConnectedComponent.mem_supp_iff C v).mp hv
    cases h
    rfl
  have incident_ne {C D : G.ConnectedComponent} (heq : C = D)
      (e₀ : C.toSimpleGraph.edgeSet) (f₀ : D.toSimpleGraph.edgeSet)
      (v : C) (w : D) (hw : (w : V) = (v : V))
      (he : v ∈ (e₀ : Sym2 C)) (hf : w ∈ (f₀ : Sym2 D))
      (hne : (emb C).mapEdgeSet e₀ ≠ (emb D).mapEdgeSet f₀) : ce C e₀ ≠ ce D f₀ := by
    subst D
    have hvertex : w = v := Subtype.ext hw
    subst w
    exact (valid C).2.1 e₀ f₀ (fun h => hne (congrArg (emb C).mapEdgeSet h)) ⟨v, he, hf⟩
  refine ⟨vertex, edge, ?_, ?_, ?_⟩
  · intro v w h
    let C := G.connectedComponentMk v
    let v' : C := ⟨v, inComp v⟩
    let w' : C := ⟨w, C.mem_supp_of_adj_mem_supp (inComp v) h⟩
    rw [vertex_eq C v', vertex_eq C w']
    exact (valid C).1 v' w' h
  · rintro e f hef ⟨v, hv, hw⟩
    obtain ⟨vₑ, hve, rfl⟩ := memLift e v hv
    obtain ⟨v𝒻, hvf, heq⟩ := memLift f (vₑ : V) hw
    have hc : comp e = comp f := ConnectedComponent.eq_of_common_vertex
      vₑ.prop (heq ▸ v𝒻.prop)
    apply incident_ne hc (lift e) (lift f) vₑ v𝒻 heq hve hvf
    simpa only [lift_eq] using hef
  · intro e v hv
    obtain ⟨w, hw, rfl⟩ := memLift e v hv
    rw [vertex_eq (comp e) w]
    exact (valid (comp e)).2.2 _ _ hw

/-- The low-degree case for connected non-bipartite class-one graphs of even order
in which every odd cut has at least `d` edges. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 2 ≤ d → d ≤ 5 → G.Connected → ¬ G.IsBipartite → G.IsRegularOfDegree d →
    Nonempty (G.lineGraph.Coloring (Fin d)) → Even (Fintype.card V) →
    (∀ S : Finset V, Odd S.card →
      d ≤ (G.edgeFinset.filter fun e => ∃ v ∈ S, ∃ w ∉ S, e = s(v, w)).card) →
    ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce

/-- The higher-degree case with the same connectivity and odd-cut restrictions. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), 6 ≤ d → G.Connected → ¬ G.IsBipartite → G.IsRegularOfDegree d →
    Nonempty (G.lineGraph.Coloring (Fin d)) → Even (Fintype.card V) →
    (∀ S : Finset V, Odd S.card →
      d ≤ (G.edgeFinset.filter fun e => ∃ v ∈ S, ∃ w ∉ S, e = s(v, w)).card) →
    ∃ (cv : V → Fin (d + 2)) (ce : G.edgeSet → Fin (d + 2)), IsTotalColoring G cv ce

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R1_H2_R1.H1 := by
  classical
  intro low high V _ _ G _ d hd _ hreg _ ⟨edge⟩
  apply paste G
  intro C
  let I : C.toSimpleGraph ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
  let col : C.toSimpleGraph.lineGraph.Coloring (Fin d) := edge.comp I.toCopy.toLineGraphEmbedding
  by_cases hb : C.toSimpleGraph.IsBipartite
  · obtain ⟨vert⟩ := hb
    exact bipartite_total vert col
  let _ : Nonempty C := C.connected_toSimpleGraph.nonempty
  let _ : Fintype C := Subtype.fintype (· ∈ C.supp)
  have hr : C.toSimpleGraph.IsRegularOfDegree d := by
    intro v
    let nbrs : C.toSimpleGraph.neighborSet v ≃ G.neighborSet v.val :=
      { toFun := fun w => ⟨w.val.val, w.prop⟩
        invFun := fun w => ⟨⟨w.val, C.mem_supp_of_adj_mem_supp v.prop w.prop⟩, w.prop⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      C.toSimpleGraph.degree v = Fintype.card (C.toSimpleGraph.neighborSet v) :=
        (C.toSimpleGraph.card_neighborSet_eq_degree v).symm
      _ = Fintype.card (G.neighborSet v.val) := Fintype.card_congr nbrs
      _ = d := (G.card_neighborSet_eq_degree v.val).trans (hreg v)
  obtain ⟨even, cuts⟩ := class_one_constraints C.toSimpleGraph (by omega) hr col
  by_cases h : d ≤ 5
  · exact low C C.toSimpleGraph d hd h C.connected_toSimpleGraph hb hr ⟨col⟩ even cuts
  · exact high C C.toSimpleGraph d (by omega) C.connected_toSimpleGraph hb hr ⟨col⟩ even cuts

end OMA.R_opg_behzads_conjecture_R1_H2_R1_H1_R1
