import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R1
import Mathlib

-- Reduction opg-list-colorings-of-edge-critical-graphs.R1.H2.R1 of step opg-list-colorings-of-edge-critical-graphs.R1.H2
-- Credit: @Carson1903

/-!
# Structural reduction and resolution of Δ ≤ 2 for Mohar's edge-critical list coloring step H2

For any Δ-edge-critical graph G satisfying the hypotheses of H2:
1. Deleting isolated vertices preserves Δ-edge-criticality, edges, lists, and palette,
   and yields a connected graph G'.
2. Every edge uv of G' satisfies Vizing's degree-sum bound deg(u) + deg(v) ≥ Δ + 2.
3. G' is 2-edge-connected (bridgeless): deleting any edge uv keeps u and v reachable.
4. Δ ≤ 1 is impossible and Δ = 2 is completely solved by greedy list coloring on a
   connected 2-regular graph with nonconstant lists of size 2.

This reduces H2 to connected, bridgeless, Vizing-degree-sum Δ-edge-critical graphs
in the two cases Δ = 3 (H1) and Δ ≥ 4 (H2).
-/

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H2_R1

open Finset
open OMA.S_opg_list_colorings_of_edge_critical_graphs

private lemma sym2_ne_of_adj_ne {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : y ≠ z) : s(x, y) ≠ s(x, z) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨_, h1⟩ | ⟨_, h2⟩
  · exact hyz h1
  · exact hxy.ne h2.symm

private lemma sym2_eq_iff_adj_cases {V : Type*} {x y u v : V}
    (h : s(x, y) = s(u, v)) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
  Sym2.eq_iff.mp h

private lemma palette_eq_edgeFinset_biUnion {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Sym2 V → Finset ℕ) :
    (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)) = G.edgeFinset.biUnion L := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset, Subtype.exists]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h⟩, fun ⟨e, he, h⟩ => ⟨e, he, h⟩⟩

/-- Vizing's elementary degree-sum bound: in a Δ-edge-critical graph, every edge uv satisfies
deg(u) + deg(v) ≥ Δ + 2. -/
private lemma vizing_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnot : ¬ EdgeColorable G G.maxDegree)
    (hcrit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    {u v : V} (huv : G.Adj u v) :
    G.maxDegree + 2 ≤ G.degree u + G.degree v := by
  classical
  by_contra hlt
  push Not at hlt
  have he : s(u, v) ∈ G.edgeSet := huv
  obtain ⟨c, hc⟩ := hcrit s(u, v) he
  let Su : Finset V := (G.neighborFinset u).erase v
  let Sv : Finset V := (G.neighborFinset v).erase u
  have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).2 huv
  have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).2 huv.symm
  have hSu : Su.card = G.degree u - 1 := by
    rw [Finset.card_erase_of_mem hv_mem, SimpleGraph.card_neighborFinset_eq_degree]
  have hSv : Sv.card = G.degree v - 1 := by
    rw [Finset.card_erase_of_mem hu_mem, SimpleGraph.card_neighborFinset_eq_degree]
  have hdu : 1 ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨v, hv_mem⟩
  have hdv : 1 ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨u, hu_mem⟩
  let used : Finset (Fin G.maxDegree) :=
    Su.image (fun w => c s(u, w)) ∪ Sv.image (fun w => c s(v, w))
  have hused_lt : used.card < Fintype.card (Fin G.maxDegree) := by
    have h1 : used.card ≤ (Su.image (fun w => c s(u, w))).card +
        (Sv.image (fun w => c s(v, w))).card := Finset.card_union_le _ _
    have h2 : (Su.image (fun w => c s(u, w))).card ≤ Su.card := Finset.card_image_le
    have h3 : (Sv.image (fun w => c s(v, w))).card ≤ Sv.card := Finset.card_image_le
    rw [Fintype.card_fin]
    omega
  have hex : ∃ α : Fin G.maxDegree, α ∉ used := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin G.maxDegree)) ⊆ used := fun x _ => hall x
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨α, hα⟩ := hex
  have hαu : ∀ w ∈ Su, α ≠ c s(u, w) := by
    intro w hw hEq
    exact hα (Finset.mem_union_left _ (Finset.mem_image.2 ⟨w, hw, hEq.symm⟩))
  have hαv : ∀ w ∈ Sv, α ≠ c s(v, w) := by
    intro w hw hEq
    exact hα (Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, hw, hEq.symm⟩))
  let c' : Sym2 V → Fin G.maxDegree := fun f => if f = s(u, v) then α else c f
  apply hnot
  refine ⟨c', fun x y z hxy hxz hyz => ?_⟩
  by_cases h1 : s(x, y) = s(u, v)
  · have h2 : s(x, z) ≠ s(u, v) := by
      rw [← h1]
      exact (sym2_ne_of_adj_ne hxy hyz).symm
    simp only [c', h1, ↓reduceIte, h2]
    rcases sym2_eq_iff_adj_cases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hαu z (Finset.mem_erase.2 ⟨hyz.symm, (G.mem_neighborFinset x z).2 hxz⟩)
    · exact hαv z (Finset.mem_erase.2 ⟨hyz.symm, (G.mem_neighborFinset x z).2 hxz⟩)
  · by_cases h2 : s(x, z) = s(u, v)
    · simp only [c', h1, ↓reduceIte, h2]
      rcases sym2_eq_iff_adj_cases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hαu y (Finset.mem_erase.2 ⟨hyz, (G.mem_neighborFinset x y).2 hxy⟩)).symm
      · exact (hαv y (Finset.mem_erase.2 ⟨hyz, (G.mem_neighborFinset x y).2 hxy⟩)).symm
    · simp only [c', h1, ↓reduceIte, h2]
      exact hc x y z (SimpleGraph.deleteEdges_adj.2 ⟨hxy, h1⟩)
        (SimpleGraph.deleteEdges_adj.2 ⟨hxz, h2⟩) hyz

/-- Every Δ-edge-critical graph is bridgeless: deleting any edge uv leaves u and v reachable. -/
private lemma no_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnot : ¬ EdgeColorable G G.maxDegree)
    (hcrit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).Reachable u v := by
  classical
  by_contra hnr
  let G' := G.deleteEdges {s(u, v)}
  have he : s(u, v) ∈ G.edgeSet := huv
  obtain ⟨c, hc⟩ := hcrit s(u, v) he
  let Su : Finset V := (G.neighborFinset u).erase v
  let Sv : Finset V := (G.neighborFinset v).erase u
  have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).2 huv
  have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).2 huv.symm
  have hdu_pos : 1 ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨v, hv_mem⟩
  have hdv_pos : 1 ≤ G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨u, hu_mem⟩
  have hdu_le : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
  have hdv_le : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
  have hSu_lt : (Su.image (fun w => c s(u, w))).card < Fintype.card (Fin G.maxDegree) := by
    calc (Su.image (fun w => c s(u, w))).card ≤ Su.card := Finset.card_image_le
      _ = G.degree u - 1 := by
        rw [Finset.card_erase_of_mem hv_mem, SimpleGraph.card_neighborFinset_eq_degree]
      _ < G.maxDegree := by omega
      _ = Fintype.card (Fin G.maxDegree) := (Fintype.card_fin _).symm
  have hSv_lt : (Sv.image (fun w => c s(v, w))).card < Fintype.card (Fin G.maxDegree) := by
    calc (Sv.image (fun w => c s(v, w))).card ≤ Sv.card := Finset.card_image_le
      _ = G.degree v - 1 := by
        rw [Finset.card_erase_of_mem hu_mem, SimpleGraph.card_neighborFinset_eq_degree]
      _ < G.maxDegree := by omega
      _ = Fintype.card (Fin G.maxDegree) := (Fintype.card_fin _).symm
  have hex_α : ∃ α : Fin G.maxDegree, α ∉ Su.image (fun w => c s(u, w)) := by
    by_contra h
    push Not at h
    have hle := Finset.card_le_card (fun x (_ : x ∈ Finset.univ) => h x)
    rw [Finset.card_univ] at hle
    omega
  have hex_β : ∃ β : Fin G.maxDegree, β ∉ Sv.image (fun w => c s(v, w)) := by
    by_contra h
    push Not at h
    have hle := Finset.card_le_card (fun x (_ : x ∈ Finset.univ) => h x)
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨α, hα⟩ := hex_α
  obtain ⟨β, hβ⟩ := hex_β
  let sw := Equiv.swap α β
  let inV : Sym2 V → Prop := fun f => ∃ x ∈ f, G'.Reachable v x
  have hinV_iff : ∀ {x y : V}, G'.Adj x y → (inV s(x, y) ↔ G'.Reachable v x) := by
    intro x y hxy
    constructor
    · rintro ⟨a, ha, hra⟩
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · exact hra
      · exact hra.trans hxy.symm.reachable
    · intro hrx
      exact ⟨x, Sym2.mem_mk_left x y, hrx⟩
  let c' : Sym2 V → Fin G.maxDegree :=
    fun f => if f = s(u, v) then α else if inV f then sw (c f) else c f
  apply hnot
  refine ⟨c', fun x y z hxy hxz hyz => ?_⟩
  by_cases h1 : s(x, y) = s(u, v)
  · have h2 : s(x, z) ≠ s(u, v) := by
      rw [← h1]
      exact (sym2_ne_of_adj_ne hxy hyz).symm
    have hxz' : G'.Adj x z := SimpleGraph.deleteEdges_adj.2 ⟨hxz, h2⟩
    simp only [c', h1, ↓reduceIte, h2]
    rcases sym2_eq_iff_adj_cases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hnotin : ¬ inV s(x, z) := by
        rw [hinV_iff hxz']
        intro hr
        exact hnr hr.symm
      rw [if_neg hnotin]
      intro hEq
      exact hα (Finset.mem_image.2
        ⟨z, Finset.mem_erase.2 ⟨hyz.symm, (G.mem_neighborFinset x z).2 hxz⟩, hEq.symm⟩)
    · have hin : inV s(x, z) := (hinV_iff hxz').2 (SimpleGraph.Reachable.refl x)
      rw [if_pos hin]
      intro hEq
      have hcb : c s(x, z) = β := by
        apply sw.injective
        rw [← hEq]
        simp [sw]
      exact hβ (Finset.mem_image.2
        ⟨z, Finset.mem_erase.2 ⟨hyz.symm, (G.mem_neighborFinset x z).2 hxz⟩, hcb⟩)
  · by_cases h2 : s(x, z) = s(u, v)
    · have hxy' : G'.Adj x y := SimpleGraph.deleteEdges_adj.2 ⟨hxy, h1⟩
      simp only [c', h1, ↓reduceIte, h2]
      rcases sym2_eq_iff_adj_cases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hnotin : ¬ inV s(x, y) := by
          rw [hinV_iff hxy']
          intro hr
          exact hnr hr.symm
        rw [if_neg hnotin]
        intro hEq
        exact hα (Finset.mem_image.2
          ⟨y, Finset.mem_erase.2 ⟨hyz, (G.mem_neighborFinset x y).2 hxy⟩, hEq⟩)
      · have hin : inV s(x, y) := (hinV_iff hxy').2 (SimpleGraph.Reachable.refl x)
        rw [if_pos hin]
        intro hEq
        have hcb : c s(x, y) = β := by
          apply sw.injective
          rw [hEq]
          simp [sw]
        exact hβ (Finset.mem_image.2
          ⟨y, Finset.mem_erase.2 ⟨hyz, (G.mem_neighborFinset x y).2 hxy⟩, hcb⟩)
    · have hxy' : G'.Adj x y := SimpleGraph.deleteEdges_adj.2 ⟨hxy, h1⟩
      have hxz' : G'.Adj x z := SimpleGraph.deleteEdges_adj.2 ⟨hxz, h2⟩
      simp only [c', h1, ↓reduceIte, h2]
      have hne : c s(x, y) ≠ c s(x, z) := hc x y z hxy' hxz' hyz
      by_cases hr : G'.Reachable v x
      · rw [if_pos ((hinV_iff hxy').2 hr), if_pos ((hinV_iff hxz').2 hr)]
        exact sw.injective.ne hne
      · rw [if_neg (mt (hinV_iff hxy').1 hr), if_neg (mt (hinV_iff hxz').1 hr)]
        exact hne

/-- Any graph with maxDegree = 1 is 1-edge-colorable. -/
private lemma edgeColorable_of_maxDegree_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree = 1) :
    EdgeColorable G G.maxDegree := by
  refine ⟨fun _ => ⟨0, by omega⟩, fun u v w huv huw hvw => ?_⟩
  exfalso
  have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (G.mem_neighborFinset u _).2 huv
    · exact (G.mem_neighborFinset u _).2 huw
  have hcard : 2 ≤ G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hpair : ({v, w} : Finset V).card = 2 := Finset.card_pair hvw
    exact hpair ▸ Finset.card_le_card hsub
  have hle := G.degree_le_maxDegree u
  omega

/-- Every connected Δ-edge-critical graph with Δ = 2 and nonconstant lists of size 2 is
list-edge-colorable. -/
private lemma list_colorable_of_two_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hreg : ∀ v : V, G.degree v = 2)
    (hbridge : ∀ u v : V, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v)
    (L : Sym2 V → Finset ℕ)
    (hsize : ∀ e ∈ G.edgeSet, (L e).card = 2)
    (hpal : 3 < (G.edgeFinset.biUnion L).card) :
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := hconn.nonempty
  have hex_inc : ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ u ≠ w ∧ L s(u, v) ≠ L s(v, w) := by
    by_contra hall
    push Not at hall
    have hdeg0 : 0 < (G.neighborFinset v₀).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v₀]; omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.1 hdeg0
    have hadj0 : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).1 hw₀
    have hstep : ∀ {d e : V} (r : G.Walk d e) (x' y' : V),
        G.Adj d x' → G.Adj e y' → L s(e, y') = L s(d, x') := by
      intro d e r
      induction r with
      | nil =>
        intro x' y' hx' hy'
        by_cases hxy' : x' = y'
        · subst hxy'; rfl
        · have h := hall x' _ y' hx'.symm hy' hxy'
          rw [Sym2.eq_swap] at h
          exact h.symm
      | @cons r₁ r₂ r₃ hr₁₂ r' ihr =>
        intro x' y' hx' hy'
        have hA : L s(r₃, y') = L s(r₂, r₁) := ihr r₁ y' hr₁₂.symm hy'
        have hB : L s(r₂, r₁) = L s(r₁, x') := by
          by_cases hxr : r₂ = x'
          · subst hxr; rw [Sym2.eq_swap]
          · exact hall r₂ r₁ x' hr₁₂.symm hx' hxr
        exact hA.trans hB
    have hsub : G.edgeFinset.biUnion L ⊆ L s(v₀, w₀) := by
      intro a ha
      obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.1 ha
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.1 he
        obtain ⟨p⟩ := hconn v₀ x
        rw [hstep p w₀ y hadj0 hxy] at hae
        exact hae
    have hcard := Finset.card_le_card hsub
    rw [hsize s(v₀, w₀) hadj0] at hcard
    omega
  obtain ⟨u, v, w, huv, hvw, huw, hLne⟩ := hex_inc
  have hex_a : ∃ a : ℕ, a ∈ L s(v, w) ∧ a ∉ L s(u, v) := by
    by_contra hsub
    push Not at hsub
    have heq : L s(v, w) = L s(u, v) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hsize s(u, v) huv, hsize s(v, w) hvw])
    exact hLne heq.symm
  obtain ⟨a, ha_vw, ha_uv⟩ := hex_a
  let H := G.deleteEdges {s(u, v)}
  have hH_adj : ∀ {x y : V}, H.Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) := by
    intro x y
    exact SimpleGraph.deleteEdges_adj
  have hH_conn : H.Connected := by
    refine SimpleGraph.Connected.mk (fun x y => ?_)
    have hreach : ∀ {a' b' : V}, G.Walk a' b' → H.Reachable a' b' := by
      intro a' b' q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hx₁₂ q' ih =>
        have hstep : H.Reachable x₁ x₂ := by
          by_cases heq : s(x₁, x₂) = s(u, v)
          · rcases sym2_eq_iff_adj_cases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hbridge x₁ x₂ hx₁₂
            · exact (hbridge x₂ x₁ hx₁₂.symm).symm
          · exact (hH_adj.2 ⟨hx₁₂, heq⟩).reachable
        exact hstep.trans ih
    obtain ⟨q⟩ := hconn x y
    exact hreach q
  obtain ⟨p_raw⟩ := hH_conn v u
  let p : H.Walk v u := p_raw.toPath.val
  have hp_nodup : p.support.Nodup := p_raw.toPath.property.support_nodup
  have hp_edges_nodup : p.edges.Nodup := SimpleGraph.Walk.edges_nodup_of_support_nodup hp_nodup
  have huv_ne : u ≠ v := huv.ne
  have hp_len_ge_two : 2 ≤ p.length := by
    by_contra hlt
    push Not at hlt
    have h0 : p.length ≠ 0 := by
      intro h0
      have hv0 := p.getVert_zero
      have hvl := p.getVert_length
      rw [h0, hv0] at hvl
      exact huv_ne hvl.symm
    have h1 : p.length = 1 := by omega
    have hadj : H.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
    rw [p.getVert_zero, ← h1, p.getVert_length] at hadj
    have hne := (hH_adj.1 hadj).2
    exact hne Sym2.eq_swap
  have hH_deg_v : H.degree v = 1 := by
    have heq : H.neighborFinset v = (G.neighborFinset v).erase u := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, hH_adj]
      constructor
      · rintro ⟨hvx, hne⟩
        refine ⟨fun h => hne (h ▸ Sym2.eq_swap), hvx⟩
      · rintro ⟨hxu, hvx⟩
        refine ⟨hvx, fun heq => ?_⟩
        rcases sym2_eq_iff_adj_cases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact huv_ne rfl
        · exact hxu rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
      Finset.card_erase_of_mem ((G.mem_neighborFinset v u).2 huv.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  have hH_deg_u : H.degree u = 1 := by
    have heq : H.neighborFinset u = (G.neighborFinset u).erase v := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, hH_adj]
      constructor
      · rintro ⟨hux, hne⟩
        refine ⟨fun h => hne (h ▸ rfl), hux⟩
      · rintro ⟨hxv, hux⟩
        refine ⟨hux, fun heq => ?_⟩
        rcases sym2_eq_iff_adj_cases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hxv rfl
        · exact huv_ne rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
      Finset.card_erase_of_mem ((G.mem_neighborFinset u v).2 huv),
      SimpleGraph.card_neighborFinset_eq_degree, hreg u]
  have hH_deg_other : ∀ x : V, x ≠ u → x ≠ v → H.degree x = 2 := by
    intro x hxu hxv
    have heq : H.neighborFinset x = G.neighborFinset x := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, hH_adj]
      constructor
      · exact And.left
      · intro hxy
        refine ⟨hxy, fun heq => ?_⟩
        rcases sym2_eq_iff_adj_cases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hxu rfl
        · exact hxv rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
      SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  have hgetVert_inj : ∀ {i j : ℕ}, i ≤ p.length → j ≤ p.length →
      p.getVert i = p.getVert j → i = j := by
    intro i j hi hj heq
    have hi' : i < p.support.length := by rw [p.length_support]; omega
    have hj' : j < p.support.length := by rw [p.length_support]; omega
    rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at heq
    exact (List.Nodup.getElem_inj_iff hp_nodup).1 heq
  have hp_snd : p.getVert 1 = w := by
    have h1 : H.Adj v (p.getVert 1) := by
      simpa only [p.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
    have h2 : H.Adj v w := by
      refine hH_adj.2 ⟨hvw, fun heq => ?_⟩
      rcases sym2_eq_iff_adj_cases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact huv_ne rfl
      · exact huw rfl
    have hmem1 : p.getVert 1 ∈ H.neighborFinset v := (H.mem_neighborFinset v _).2 h1
    have hmem2 : w ∈ H.neighborFinset v := (H.mem_neighborFinset v _).2 h2
    have hcard1 : (H.neighborFinset v).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hH_deg_v]
    exact Finset.card_le_one.1 (le_of_eq hcard1) _ hmem1 _ hmem2
  have hmem_all : ∀ x : V, x ∈ p.support := by
    have hclosed : ∀ x ∈ p.support, ∀ y : V, H.Adj x y → y ∈ p.support := by
      intro x hx y hxy
      obtain ⟨k, hk_lt, hxk⟩ := List.mem_iff_getElem.1 hx
      have hk : k ≤ p.length := by rw [p.length_support] at hk_lt; omega
      have hgk : p.getVert k = x := by rw [p.getVert_eq_support_getElem hk, hxk]
      by_cases hk0 : k = 0
      · subst hk0
        rw [p.getVert_zero] at hgk
        subst hgk
        have h1 : H.Adj v (p.getVert 1) := by
          simpa only [p.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
        have hcard1 : (H.neighborFinset v).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hH_deg_v]
        have hy1 : y = p.getVert 1 := Finset.card_le_one.1 (le_of_eq hcard1) y
          ((H.mem_neighborFinset v y).2 hxy) _ ((H.mem_neighborFinset v _).2 h1)
        rw [hy1]
        exact p.getVert_mem_support 1
      · by_cases hkl : k = p.length
        · subst hkl
          rw [p.getVert_length] at hgk
          subst hgk
          have h1 : H.Adj u (p.getVert (p.length - 1)) := by
            have ha := p.adj_getVert_succ (i := p.length - 1) (by omega)
            have hlen : p.length - 1 + 1 = p.length := by omega
            rw [hlen, p.getVert_length] at ha
            exact ha.symm
          have hcard1 : (H.neighborFinset u).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hH_deg_u]
          have hy1 : y = p.getVert (p.length - 1) := Finset.card_le_one.1 (le_of_eq hcard1) y
            ((H.mem_neighborFinset u y).2 hxy) _ ((H.mem_neighborFinset u _).2 h1)
          rw [hy1]
          exact p.getVert_mem_support (p.length - 1)
        · have hxu : x ≠ u := by
            intro heq
            exact hkl (hgetVert_inj hk (le_refl _) (hgk.trans (heq.trans p.getVert_length.symm)))
          have hxv : x ≠ v := by
            intro heq
            exact hk0 (hgetVert_inj hk (Nat.zero_le _) (hgk.trans (heq.trans p.getVert_zero.symm)))
          have hadj_prev : H.Adj x (p.getVert (k - 1)) := by
            have ha := p.adj_getVert_succ (i := k - 1) (by omega)
            have hk1 : k - 1 + 1 = k := by omega
            rw [hk1, hgk] at ha
            exact ha.symm
          have hadj_next : H.Adj x (p.getVert (k + 1)) := by
            have ha := p.adj_getVert_succ (i := k) (by omega)
            rw [hgk] at ha
            exact ha
          have hne_pn : p.getVert (k - 1) ≠ p.getVert (k + 1) := by
            intro heq
            have hkj := hgetVert_inj (by omega) (by omega) heq
            omega
          have hsub : ({p.getVert (k - 1), p.getVert (k + 1)} : Finset V) ⊆ H.neighborFinset x := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (H.mem_neighborFinset x _).2 hadj_prev
            · exact (H.mem_neighborFinset x _).2 hadj_next
          have heq_nb : ({p.getVert (k - 1), p.getVert (k + 1)} : Finset V) = H.neighborFinset x :=
            Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_pair hne_pn, SimpleGraph.card_neighborFinset_eq_degree,
                hH_deg_other x hxu hxv])
          have hymem : y ∈ ({p.getVert (k - 1), p.getVert (k + 1)} : Finset V) := by
            rw [heq_nb]
            exact (H.mem_neighborFinset x y).2 hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
          rcases hymem with rfl | rfl
          · exact p.getVert_mem_support (k - 1)
          · exact p.getVert_mem_support (k + 1)
    intro x
    obtain ⟨q⟩ := hH_conn v x
    have hv_mem : v ∈ p.support := by
      simpa only [p.getVert_zero] using p.getVert_mem_support 0
    have hwalk : ∀ {a' b' : V}, H.Walk a' b' → a' ∈ p.support → b' ∈ p.support := by
      intro a' b' r
      induction r with
      | nil => exact id
      | @cons x₁ x₂ x₃ hx₁₂ r' ih =>
        intro hx₁
        exact ih (hclosed x₁ hx₁ x₂ hx₁₂)
    exact hwalk q hv_mem
  have hedge_G : ∀ i : ℕ, (hi : i < p.length) → p.edges[i]'(by rw [p.length_edges]; exact hi) ∈ G.edgeSet := by
    intro i hi
    rw [p.getElem_edges (by rw [p.length_edges]; exact hi)]
    exact (hH_adj.1 (p.adj_getVert_succ hi)).1
  have hedge0 : p.edges[0]'(by rw [p.length_edges]; omega) = s(v, w) := by
    rw [p.getElem_edges (by rw [p.length_edges]; omega), p.getVert_zero, hp_snd]
  have hex_col : ∀ n (hn : n ≤ p.length), 1 ≤ n →
      ∃ f : ℕ → ℕ, f 0 = a ∧
        (∀ i (hi : i < n), f i ∈ L (p.edges[i]'(by rw [p.length_edges]; omega))) ∧
        (∀ i, i + 1 < n → f (i + 1) ≠ f i) := by
    intro n
    induction n with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro hm _
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨fun _ => a, rfl, ?_, ?_⟩
        · intro i hi
          have hi0 : i = 0 := by omega
          subst hi0
          rw [hedge0]
          exact ha_vw
        · intro i hi; omega
      · obtain ⟨f, hf0, hfmem, hfne⟩ := ih (by omega) (by omega)
        have hcard2 : 1 < (L (p.edges[m]'(by rw [p.length_edges]; omega))).card := by
          rw [hsize _ (hedge_G m (by omega))]; omega
        obtain ⟨b, hb_mem, hb_ne⟩ := Finset.exists_mem_ne hcard2 (f (m - 1))
        refine ⟨fun i => if i = m then b else f i, ?_, ?_, ?_⟩
        · simp [Ne.symm hm0, hf0]
        · intro i hi
          by_cases him : i = m
          · subst him; simp [hb_mem]
          · simp only [him, ↓reduceIte]
            exact hfmem i (by omega)
        · intro i hi
          by_cases him : i + 1 = m
          · have hi_eq : i = m - 1 := by omega
            have hne_im : i ≠ m := by omega
            simp only [him, ↓reduceIte, hne_im]
            rw [hi_eq]
            exact hb_ne
          · have hne_im : i ≠ m := by omega
            simp only [him, ↓reduceIte, hne_im]
            exact hfne i (by omega)
  obtain ⟨f, hf0, hfmem, hfne⟩ := hex_col p.length (le_refl _) (by omega)
  have hcard_uv : 1 < (L s(u, v)).card := by rw [hsize s(u, v) huv]; omega
  obtain ⟨c_uv, hc_uv_mem, hc_uv_last⟩ := Finset.exists_mem_ne hcard_uv (f (p.length - 1))
  have hc_uv_ne_a : c_uv ≠ a := fun h => ha_uv (h ▸ hc_uv_mem)
  let c : Sym2 V → ℕ := fun e =>
    if e = s(u, v) then c_uv
    else if h : ∃ i : Fin p.length, p.edges[i.val]'(by rw [p.length_edges]; exact i.isLt) = e then
      f (Classical.choose h).val
    else 0
  have hc_uv_eq : c s(u, v) = c_uv := if_pos rfl
  have hc_edge_eq : ∀ (i : ℕ) (hi : i < p.length),
      c (p.edges[i]'(by rw [p.length_edges]; exact hi)) = f i := by
    intro i hi
    have hne_uv : p.edges[i]'(by rw [p.length_edges]; exact hi) ≠ s(u, v) := by
      have hmem : p.edges[i]'(by rw [p.length_edges]; exact hi) ∈ p.edges := List.getElem_mem _
      have hHmem := p.edges_subset_edgeSet hmem
      intro heq
      rw [heq] at hHmem
      exact (hH_adj.1 hHmem).2 rfl
    have hex : ∃ j : Fin p.length, p.edges[j.val]'(by rw [p.length_edges]; exact j.isLt) =
        p.edges[i]'(by rw [p.length_edges]; exact hi) := ⟨⟨i, hi⟩, rfl⟩
    simp only [c, hne_uv, ↓reduceIte, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have hij : (Classical.choose hex).val = i :=
      (List.Nodup.getElem_inj_iff hp_edges_nodup).1 hspec
    rw [hij]
  have hedge_in_p : ∀ {x y : V}, H.Adj x y →
      ∃ i : Fin p.length, p.edges[i.val]'(by rw [p.length_edges]; exact i.isLt) = s(x, y) := by
    intro x y hxy
    obtain ⟨k, hk_lt, hxk⟩ := List.mem_iff_getElem.1 (hmem_all x)
    have hk : k ≤ p.length := by rw [p.length_support] at hk_lt; omega
    have hgk : p.getVert k = x := by rw [p.getVert_eq_support_getElem hk, hxk]
    by_cases hk0 : k = 0
    · subst hk0
      rw [p.getVert_zero] at hgk
      subst hgk
      have h1 : H.Adj v (p.getVert 1) := by
        simpa only [p.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
      have hcard1 : (H.neighborFinset v).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hH_deg_v]
      have hy1 : y = p.getVert 1 := Finset.card_le_one.1 (le_of_eq hcard1) y
        ((H.mem_neighborFinset v y).2 hxy) _ ((H.mem_neighborFinset v _).2 h1)
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [p.getElem_edges (by rw [p.length_edges]; omega), p.getVert_zero, hy1]
    · by_cases hkl : k = p.length
      · subst hkl
        rw [p.getVert_length] at hgk
        subst hgk
        have h1 : H.Adj u (p.getVert (p.length - 1)) := by
          have ha := p.adj_getVert_succ (i := p.length - 1) (by omega)
          have hlen : p.length - 1 + 1 = p.length := by omega
          rw [hlen, p.getVert_length] at ha
          exact ha.symm
        have hcard1 : (H.neighborFinset u).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hH_deg_u]
        have hy1 : y = p.getVert (p.length - 1) := Finset.card_le_one.1 (le_of_eq hcard1) y
          ((H.mem_neighborFinset u y).2 hxy) _ ((H.mem_neighborFinset u _).2 h1)
        refine ⟨⟨p.length - 1, by omega⟩, ?_⟩
        rw [p.getElem_edges (by rw [p.length_edges]; omega)]
        have hlen : p.length - 1 + 1 = p.length := by omega
        rw [hlen, p.getVert_length, hy1, Sym2.eq_swap]
      · have hxu : x ≠ u := by
          intro heq
          exact hkl (hgetVert_inj hk (le_refl _) (hgk.trans (heq.trans p.getVert_length.symm)))
        have hxv : x ≠ v := by
          intro heq
          exact hk0 (hgetVert_inj hk (Nat.zero_le _) (hgk.trans (heq.trans p.getVert_zero.symm)))
        have hadj_prev : H.Adj x (p.getVert (k - 1)) := by
          have ha := p.adj_getVert_succ (i := k - 1) (by omega)
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1, hgk] at ha; exact ha.symm
        have hadj_next : H.Adj x (p.getVert (k + 1)) := by
          have ha := p.adj_getVert_succ (i := k) (by omega)
          rw [hgk] at ha; exact ha
        have hne_pn : p.getVert (k - 1) ≠ p.getVert (k + 1) := by
          intro heq; have := hgetVert_inj (by omega) (by omega) heq; omega
        have heq_nb : ({p.getVert (k - 1), p.getVert (k + 1)} : Finset V) = H.neighborFinset x :=
          Finset.eq_of_subset_of_card_le (by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (H.mem_neighborFinset x _).2 hadj_prev
            · exact (H.mem_neighborFinset x _).2 hadj_next)
            (by rw [Finset.card_pair hne_pn, SimpleGraph.card_neighborFinset_eq_degree,
              hH_deg_other x hxu hxv])
        have hymem : y ∈ ({p.getVert (k - 1), p.getVert (k + 1)} : Finset V) := by
          rw [heq_nb]; exact (H.mem_neighborFinset x y).2 hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
        rcases hymem with rfl | rfl
        · refine ⟨⟨k - 1, by omega⟩, ?_⟩
          rw [p.getElem_edges (by rw [p.length_edges]; omega)]
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1, hgk, Sym2.eq_swap]
        · refine ⟨⟨k, by omega⟩, ?_⟩
          rw [p.getElem_edges (by rw [p.length_edges]; omega), hgk]
  refine ⟨c, ?_, ?_⟩
  · intro x y z hxy hxz hyz
    by_cases hxv : x = v
    · subst hxv
      have heq_nb : ({u, w} : Finset V) = G.neighborFinset x :=
        Finset.eq_of_subset_of_card_le (by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact (G.mem_neighborFinset x _).2 huv.symm
          · exact (G.mem_neighborFinset x _).2 hvw)
          (by rw [Finset.card_pair huw, SimpleGraph.card_neighborFinset_eq_degree, hreg x])
      have hy : y ∈ ({u, w} : Finset V) := heq_nb ▸ (G.mem_neighborFinset x y).2 hxy
      have hz : z ∈ ({u, w} : Finset V) := heq_nb ▸ (G.mem_neighborFinset x z).2 hxz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · exact (hyz rfl).elim
      · rw [Sym2.eq_swap, hc_uv_eq, ← hedge0, hc_edge_eq 0 (by omega), hf0]
        exact hc_uv_ne_a
      · rw [Sym2.eq_swap (a := x) (b := z), hc_uv_eq, ← hedge0, hc_edge_eq 0 (by omega), hf0]
        exact hc_uv_ne_a.symm
      · exact (hyz rfl).elim
    · by_cases hxu : x = u
      · subst hxu
        let w' := p.getVert (p.length - 1)
        have hw'_H : H.Adj x w' := by
          have ha := p.adj_getVert_succ (i := p.length - 1) (by omega)
          have hlen : p.length - 1 + 1 = p.length := by omega
          rw [hlen, p.getVert_length] at ha
          exact ha.symm
        have hw'_G : G.Adj x w' := (hH_adj.1 hw'_H).1
        have hvw' : v ≠ w' := by
          intro hEq
          rw [← hEq] at hw'_H
          exact (hH_adj.1 hw'_H).2 rfl
        have heq_nb : ({v, w'} : Finset V) = G.neighborFinset x :=
          Finset.eq_of_subset_of_card_le (by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact (G.mem_neighborFinset x _).2 huv
            · exact (G.mem_neighborFinset x _).2 hw'_G)
            (by rw [Finset.card_pair hvw', SimpleGraph.card_neighborFinset_eq_degree, hreg x])
        have hy : y ∈ ({v, w'} : Finset V) := heq_nb ▸ (G.mem_neighborFinset x y).2 hxy
        have hz : z ∈ ({v, w'} : Finset V) := heq_nb ▸ (G.mem_neighborFinset x z).2 hxz
        have hlast : p.edges[p.length - 1]'(by rw [p.length_edges]; omega) = s(x, w') := by
          rw [p.getElem_edges (by rw [p.length_edges]; omega)]
          have hlen : p.length - 1 + 1 = p.length := by omega
          rw [hlen, p.getVert_length, Sym2.eq_swap]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
        rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
        · exact (hyz rfl).elim
        · rw [hc_uv_eq, ← hlast, hc_edge_eq (p.length - 1) (by omega)]
          exact hc_uv_last
        · rw [hc_uv_eq, ← hlast, hc_edge_eq (p.length - 1) (by omega)]
          exact hc_uv_last.symm
        · exact (hyz rfl).elim
      · obtain ⟨k, hk_lt, hxk⟩ := List.mem_iff_getElem.1 (hmem_all x)
        have hk : k ≤ p.length := by rw [p.length_support] at hk_lt; omega
        have hgk : p.getVert k = x := by rw [p.getVert_eq_support_getElem hk, hxk]
        have hk0 : k ≠ 0 := by
          intro h0; subst h0; rw [p.getVert_zero] at hgk; exact hxv hgk.symm
        have hkl : k ≠ p.length := by
          intro hl; subst hl; rw [p.getVert_length] at hgk; exact hxu hgk.symm
        have hadj_prev : G.Adj x (p.getVert (k - 1)) := by
          have ha := (hH_adj.1 (p.adj_getVert_succ (i := k - 1) (by omega))).1
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1, hgk] at ha; exact ha.symm
        have hadj_next : G.Adj x (p.getVert (k + 1)) := by
          have ha := (hH_adj.1 (p.adj_getVert_succ (i := k) (by omega))).1
          rw [hgk] at ha; exact ha
        have hne_pn : p.getVert (k - 1) ≠ p.getVert (k + 1) := by
          intro heq; have := hgetVert_inj (by omega) (by omega) heq; omega
        have heq_nb : ({p.getVert (k - 1), p.getVert (k + 1)} : Finset V) = G.neighborFinset x :=
          Finset.eq_of_subset_of_card_le (by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact (G.mem_neighborFinset x _).2 hadj_prev
            · exact (G.mem_neighborFinset x _).2 hadj_next)
            (by rw [Finset.card_pair hne_pn, SimpleGraph.card_neighborFinset_eq_degree, hreg x])
        have hy : y ∈ ({p.getVert (k - 1), p.getVert (k + 1)} : Finset V) :=
          heq_nb ▸ (G.mem_neighborFinset x y).2 hxy
        have hz : z ∈ ({p.getVert (k - 1), p.getVert (k + 1)} : Finset V) :=
          heq_nb ▸ (G.mem_neighborFinset x z).2 hxz
        have hep : p.edges[k - 1]'(by rw [p.length_edges]; omega) = s(x, p.getVert (k - 1)) := by
          rw [p.getElem_edges (by rw [p.length_edges]; omega)]
          have hk1 : k - 1 + 1 = k := by omega
          rw [hk1, hgk, Sym2.eq_swap]
        have hen : p.edges[k]'(by rw [p.length_edges]; omega) = s(x, p.getVert (k + 1)) := by
          rw [p.getElem_edges (by rw [p.length_edges]; omega), hgk]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
        rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
        · exact (hyz rfl).elim
        · rw [← hep, ← hen, hc_edge_eq (k - 1) (by omega), hc_edge_eq k (by omega)]
          have hk1 : k - 1 + 1 = k := by omega
          have hne := hfne (k - 1) (by omega)
          rw [hk1] at hne
          exact hne.symm
        · rw [← hep, ← hen, hc_edge_eq (k - 1) (by omega), hc_edge_eq k (by omega)]
          have hk1 : k - 1 + 1 = k := by omega
          have hne := hfne (k - 1) (by omega)
          rw [hk1] at hne
          exact hne
        · exact (hyz rfl).elim
  · intro e he
    by_cases heuv : e = s(u, v)
    · subst heuv
      rw [hc_uv_eq]
      exact hc_uv_mem
    · induction e using Sym2.ind with
      | _ x y =>
        have hxy : H.Adj x y := hH_adj.2 ⟨he, heuv⟩
        obtain ⟨⟨i, hi⟩, hpi⟩ := hedge_in_p hxy
        rw [← hpi, hc_edge_eq i hi]
        exact hfmem i hi

/-- Restricting a Δ-edge-critical graph to its non-isolated vertices produces a connected,
bridgeless, Vizing-degree-sum Δ-edge-critical graph preserving Δ, edges, lists, and palette. -/
private lemma reduce_to_connected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnot : ¬ EdgeColorable G G.maxDegree)
    (hcrit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (L : Sym2 V → Finset ℕ) (hsize : ∀ e ∈ G.edgeSet, (L e).card = G.maxDegree)
    (hpal_lt : (G.edgeFinset.biUnion L).card < G.edgeFinset.card)
    (hpal_gt : G.maxDegree + 1 < (G.edgeFinset.biUnion L).card)
    (hco : ∀ a ∈ G.edgeFinset.biUnion L, ∀ b ∈ G.edgeFinset.biUnion L, a ≠ b →
      ∃ e ∈ G.edgeSet, a ∈ L e ∧ b ∈ L e)
    (hcount : (G.edgeFinset.biUnion L).card * ((G.edgeFinset.biUnion L).card - 1) ≤
      G.edgeFinset.card * G.maxDegree * (G.maxDegree - 1)) :
    ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (G' : SimpleGraph V') (_ : DecidableRel G'.Adj)
      (L' : Sym2 V' → Finset ℕ),
      G'.Connected ∧
      2 ≤ G'.maxDegree ∧
      ¬ EdgeColorable G' G'.maxDegree ∧
      (∀ e ∈ G'.edgeSet, EdgeColorable (G'.deleteEdges {e}) G'.maxDegree) ∧
      (∀ u v : V', G'.Adj u v → G'.maxDegree + 2 ≤ G'.degree u + G'.degree v) ∧
      (∀ u v : V', G'.Adj u v → (G'.deleteEdges {s(u, v)}).Reachable u v) ∧
      (∀ e ∈ G'.edgeSet, (L' e).card = G'.maxDegree) ∧
      (G'.edgeFinset.biUnion L').card < G'.edgeFinset.card ∧
      G'.maxDegree + 1 < (G'.edgeFinset.biUnion L').card ∧
      (∀ a ∈ G'.edgeFinset.biUnion L', ∀ b ∈ G'.edgeFinset.biUnion L', a ≠ b →
        ∃ e ∈ G'.edgeSet, a ∈ L' e ∧ b ∈ L' e) ∧
      (G'.edgeFinset.biUnion L').card * ((G'.edgeFinset.biUnion L').card - 1) ≤
        G'.edgeFinset.card * G'.maxDegree * (G'.maxDegree - 1) ∧
      ((∃ c' : Sym2 V' → ℕ, IsProperEdgeColoring G' c' ∧ ∀ e ∈ G'.edgeSet, c' e ∈ L' e) →
        ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e) := by
  classical
  have hE_pos : 0 < G.edgeFinset.card := by omega
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 hE_pos
  have hΔ_pos : 1 ≤ G.maxDegree := by
    induction e₀ using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he₀
      have h1 : 1 ≤ G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.2 ⟨v, (G.mem_neighborFinset u v).2 huv⟩
      exact h1.trans (G.degree_le_maxDegree u)
  have hΔ_ge2 : 2 ≤ G.maxDegree := by
    by_contra hlt
    have h1 : G.maxDegree = 1 := by omega
    exact hnot (edgeColorable_of_maxDegree_eq_one G h1)
  let V' : Type := {v : V // ∃ w : V, G.Adj v w}
  let G' : SimpleGraph V' := G.comap Subtype.val
  let L' : Sym2 V' → Finset ℕ := fun e => L (Sym2.map Subtype.val e)
  have hV'_ne : Nonempty V' := by
    induction e₀ using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he₀
      exact ⟨⟨u, v, huv⟩⟩
  have hdeg_eq : ∀ x : V', G'.degree x = G.degree x.val := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      exact (G.mem_neighborFinset x.val y.val).2 ((G'.mem_neighborFinset x y).1 hy)
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro w hw
      have hadj : G.Adj x.val w := (G.mem_neighborFinset x.val w).1 hw
      exact ⟨⟨w, x.val, hadj.symm⟩, (G'.mem_neighborFinset x _).2 hadj, rfl⟩
  have hmax_eq : G'.maxDegree = G.maxDegree := by
    apply le_antisymm
    · apply G'.maxDegree_le_of_forall_degree_le
      intro x
      rw [hdeg_eq x]
      exact G.degree_le_maxDegree x.val
    · apply G.maxDegree_le_of_forall_degree_le
      intro v
      by_cases hv : ∃ w, G.Adj v w
      · rw [← hdeg_eq ⟨v, hv⟩]
        exact G'.degree_le_maxDegree ⟨v, hv⟩
      · have hzero : G.degree v = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
          exact fun h => hv ⟨w, h⟩
        omega
  have hedge_card : G'.edgeFinset.card = G.edgeFinset.card := by
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G'.Adj x y := SimpleGraph.mem_edgeFinset.1 he
        exact SimpleGraph.mem_edgeFinset.2 hxy
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.1 he
        exact ⟨s(⟨u, v, huv⟩, ⟨v, u, huv.symm⟩), SimpleGraph.mem_edgeFinset.2 huv, rfl⟩
  have hpal_eq : G'.edgeFinset.biUnion L' = G.edgeFinset.biUnion L := by
    ext a
    simp only [Finset.mem_biUnion, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨e, he, hae⟩
      induction e using Sym2.ind with
      | _ x y =>
        exact ⟨s(x.val, y.val), he, hae⟩
    · rintro ⟨e, he, hae⟩
      induction e using Sym2.ind with
      | _ u v =>
        exact ⟨s(⟨u, v, he⟩, ⟨v, u, he.symm⟩), he, hae⟩
  have hnot' : ¬ EdgeColorable G' G'.maxDegree := by
    rintro ⟨c', hc'⟩
    apply hnot
    let c : Sym2 V → Fin G.maxDegree := fun e =>
      if h : ∃ e' : Sym2 V', Sym2.map Subtype.val e' = e then
        Fin.cast hmax_eq (c' (Classical.choose h))
      else ⟨0, by omega⟩
    have hc_val : ∀ x y : V', c s(x.val, y.val) = Fin.cast hmax_eq (c' s(x, y)) := by
      intro x y
      have hex : ∃ e' : Sym2 V', Sym2.map Subtype.val e' = s(x.val, y.val) := ⟨s(x, y), rfl⟩
      simp only [c, hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      have heq : Classical.choose hex = s(x, y) :=
        Sym2.map.injective Subtype.val_injective hspec
      rw [heq]
    refine ⟨c, fun u v w huv huw hvw => ?_⟩
    let u' : V' := ⟨u, v, huv⟩
    let v' : V' := ⟨v, u, huv.symm⟩
    let w' : V' := ⟨w, u, huw.symm⟩
    change c s(u'.val, v'.val) ≠ c s(u'.val, w'.val)
    rw [hc_val u' v', hc_val u' w']
    intro heq
    have hne : v' ≠ w' := fun h => hvw (congrArg Subtype.val h)
    exact hc' u' v' w' huv huw hne (Fin.cast_injective hmax_eq heq)
  have hcrit' : ∀ e ∈ G'.edgeSet, EdgeColorable (G'.deleteEdges {e}) G'.maxDegree := by
    intro e he
    have heG : Sym2.map Subtype.val e ∈ G.edgeSet := by
      induction e using Sym2.ind with
      | _ x y => exact he
    obtain ⟨c, hc⟩ := hcrit (Sym2.map Subtype.val e) heG
    refine ⟨fun f => Fin.cast hmax_eq.symm (c (Sym2.map Subtype.val f)), fun x y z hxy hxz hyz => ?_⟩
    have hxy' : (G.deleteEdges {Sym2.map Subtype.val e}).Adj x.val y.val := by
      rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
      refine ⟨hxy.1, fun h => hxy.2 (Sym2.map.injective Subtype.val_injective h)⟩
    have hxz' : (G.deleteEdges {Sym2.map Subtype.val e}).Adj x.val z.val := by
      rw [SimpleGraph.deleteEdges_adj] at hxz ⊢
      refine ⟨hxz.1, fun h => hxz.2 (Sym2.map.injective Subtype.val_injective h)⟩
    have hne : y.val ≠ z.val := fun h => hyz (Subtype.ext h)
    exact (Fin.cast_injective hmax_eq.symm).ne (hc x.val y.val z.val hxy' hxz' hne)
  have hconn' : G'.Connected := by
    refine SimpleGraph.Connected.mk (fun u v => ?_)
    by_contra hnr
    obtain ⟨u₁, hu₁⟩ := u.property
    obtain ⟨v₁, hv₁⟩ := v.property
    let u₁' : V' := ⟨u₁, u.val, hu₁.symm⟩
    let v₁' : V' := ⟨v₁, v.val, hv₁.symm⟩
    have hu₁' : G'.Adj u u₁' := hu₁
    have hv₁' : G'.Adj v v₁' := hv₁
    have heu : s(u, u₁') ∈ G'.edgeSet := hu₁'
    have hev : s(v, v₁') ∈ G'.edgeSet := hv₁'
    obtain ⟨c₁, hc₁⟩ := hcrit' s(u, u₁') heu
    obtain ⟨c₂, hc₂⟩ := hcrit' s(v, v₁') hev
    let inU : Sym2 V' → Prop := fun f => ∃ x ∈ f, G'.Reachable u x
    have hinU_iff : ∀ {x y : V'}, G'.Adj x y → (inU s(x, y) ↔ G'.Reachable u x) := by
      intro x y hxy
      constructor
      · rintro ⟨a, ha, hra⟩
        rcases Sym2.mem_iff.mp ha with rfl | rfl
        · exact hra
        · exact hra.trans hxy.symm.reachable
      · intro hrx
        exact ⟨x, Sym2.mem_mk_left x y, hrx⟩
    apply hnot'
    refine ⟨fun f => if inU f then c₂ f else c₁ f, fun x y z hxy hxz hyz => ?_⟩
    dsimp only
    by_cases hr : G'.Reachable u x
    · rw [if_pos ((hinU_iff hxy).2 hr), if_pos ((hinU_iff hxz).2 hr)]
      have hne_xy : s(x, y) ≠ s(v, v₁') := by
        intro heq
        rcases sym2_eq_iff_adj_cases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hnr hr
        · exact hnr (hr.trans hv₁'.symm.reachable)
      have hne_xz : s(x, z) ≠ s(v, v₁') := by
        intro heq
        rcases sym2_eq_iff_adj_cases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hnr hr
        · exact hnr (hr.trans hv₁'.symm.reachable)
      exact hc₂ x y z (SimpleGraph.deleteEdges_adj.2 ⟨hxy, hne_xy⟩)
        (SimpleGraph.deleteEdges_adj.2 ⟨hxz, hne_xz⟩) hyz
    · rw [if_neg (mt (hinU_iff hxy).1 hr), if_neg (mt (hinU_iff hxz).1 hr)]
      have hne_xy : s(x, y) ≠ s(u, u₁') := by
        intro heq
        rcases sym2_eq_iff_adj_cases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hr (SimpleGraph.Reachable.refl _)
        · exact hr hu₁'.reachable
      have hne_xz : s(x, z) ≠ s(u, u₁') := by
        intro heq
        rcases sym2_eq_iff_adj_cases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hr (SimpleGraph.Reachable.refl _)
        · exact hr hu₁'.reachable
      exact hc₁ x y z (SimpleGraph.deleteEdges_adj.2 ⟨hxy, hne_xy⟩)
        (SimpleGraph.deleteEdges_adj.2 ⟨hxz, hne_xz⟩) hyz
  have hlift : (∃ c' : Sym2 V' → ℕ, IsProperEdgeColoring G' c' ∧ ∀ e ∈ G'.edgeSet, c' e ∈ L' e) →
      ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e := by
    rintro ⟨c', hc', hL'⟩
    let c : Sym2 V → ℕ := fun e =>
      if h : ∃ e' : Sym2 V', Sym2.map Subtype.val e' = e then
        c' (Classical.choose h)
      else 0
    have hc_val : ∀ x y : V', c s(x.val, y.val) = c' s(x, y) := by
      intro x y
      have hex : ∃ e' : Sym2 V', Sym2.map Subtype.val e' = s(x.val, y.val) := ⟨s(x, y), rfl⟩
      simp only [c, hex, ↓reduceDIte]
      have hspec : Sym2.map Subtype.val (Classical.choose hex) = Sym2.map Subtype.val s(x, y) :=
        Classical.choose_spec hex
      rw [Sym2.map.injective Subtype.val_injective hspec]
    refine ⟨c, ?_, ?_⟩
    · intro u v w huv huw hvw
      let u' : V' := ⟨u, v, huv⟩
      let v' : V' := ⟨v, u, huv.symm⟩
      let w' : V' := ⟨w, u, huw.symm⟩
      change c s(u'.val, v'.val) ≠ c s(u'.val, w'.val)
      rw [hc_val u' v', hc_val u' w']
      exact hc' u' v' w' huv huw (fun h => hvw (congrArg Subtype.val h))
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        let u' : V' := ⟨u, v, he⟩
        let v' : V' := ⟨v, u, he.symm⟩
        change c s(u'.val, v'.val) ∈ L s(u'.val, v'.val)
        rw [hc_val u' v']
        exact hL' s(u', v') he
  refine ⟨V', inferInstance, inferInstance, G', inferInstance, L', hconn',
    hmax_eq.symm ▸ hΔ_ge2, hnot', hcrit',
    fun u v huv => vizing_degree_sum G' hnot' hcrit' huv,
    fun u v huv => no_bridge G' hnot' hcrit' huv, ?_, ?_, ?_, ?_, ?_, hlift⟩
  · intro e he
    rw [hmax_eq]
    induction e using Sym2.ind with
    | _ x y => exact hsize s(x.val, y.val) he
  · rw [hpal_eq, hedge_card]; exact hpal_lt
  · rw [hpal_eq, hmax_eq]; exact hpal_gt
  · rw [hpal_eq]
    intro a ha b hb hab
    obtain ⟨e, he, hae, hbe⟩ := hco a ha b hb hab
    induction e using Sym2.ind with
    | _ u v =>
      exact ⟨s(⟨u, v, he⟩, ⟨v, u, he.symm⟩), he, hae, hbe⟩
  · rw [hpal_eq, hedge_card, hmax_eq]; exact hcount

/-- Case Δ = 3: connected, bridgeless, Vizing-degree-sum 3-edge-critical graphs
under the normalized larger-palette list hypotheses. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    G.maxDegree = 3 →
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    (∀ u v : V, G.Adj u v → 5 ≤ G.degree u + G.degree v) →
    (∀ u v : V, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = 3) →
      (G.edgeFinset.biUnion L).card < G.edgeFinset.card →
      4 < (G.edgeFinset.biUnion L).card →
      (∀ a ∈ G.edgeFinset.biUnion L, ∀ b ∈ G.edgeFinset.biUnion L, a ≠ b →
        ∃ e ∈ G.edgeSet, a ∈ L e ∧ b ∈ L e) →
      (G.edgeFinset.biUnion L).card * ((G.edgeFinset.biUnion L).card - 1) ≤
        G.edgeFinset.card * 6 →
      ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

/-- Case Δ ≥ 4: connected, bridgeless, Vizing-degree-sum Δ-edge-critical graphs
under the normalized larger-palette list hypotheses. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    4 ≤ G.maxDegree →
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    (∀ u v : V, G.Adj u v → G.maxDegree + 2 ≤ G.degree u + G.degree v) →
    (∀ u v : V, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
      (G.edgeFinset.biUnion L).card < G.edgeFinset.card →
      G.maxDegree + 1 < (G.edgeFinset.biUnion L).card →
      (∀ a ∈ G.edgeFinset.biUnion L, ∀ b ∈ G.edgeFinset.biUnion L, a ≠ b →
        ∃ e ∈ G.edgeSet, a ∈ L e ∧ b ∈ L e) →
      (G.edgeFinset.biUnion L).card * ((G.edgeFinset.biUnion L).card - 1) ≤
        G.edgeFinset.card * G.maxDegree * (G.maxDegree - 1) →
      ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

theorem main : H1 → H2 → OMA.R_opg_list_colorings_of_edge_critical_graphs_R1.H2 := by
  intro h3 h4 V _ _ G _ hnot hcrit L hsize hpal_lt hpal_gt hco hcount
  change (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card < G.edgeFinset.card at hpal_lt
  change G.maxDegree + 1 < (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card at hpal_gt
  change ∀ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
    ∀ b ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val), a ≠ b →
    ∃ e ∈ G.edgeSet, a ∈ L e ∧ b ∈ L e at hco
  change (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card *
    ((Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card - 1) ≤
    G.edgeFinset.card * G.maxDegree * (G.maxDegree - 1) at hcount
  rw [palette_eq_edgeFinset_biUnion G L] at hpal_lt hpal_gt hco hcount
  obtain ⟨V', _, _, G', _, L', hconn', hΔ2, hnot', hcrit', hvizing, hbridge,
    hsize', hpal_lt', hpal_gt', hco', hcount', hlift⟩ :=
    reduce_to_connected G hnot hcrit L hsize hpal_lt hpal_gt hco hcount
  apply hlift
  by_cases h2 : G'.maxDegree = 2
  · have hreg : ∀ v : V', G'.degree v = 2 := by
      intro v
      have hle : G'.degree v ≤ 2 := h2 ▸ G'.degree_le_maxDegree v
      have hex_nb : ∃ w : V', G'.Adj v w := by
        have hE : 0 < G'.edgeFinset.card := by omega
        obtain ⟨e, he⟩ := Finset.card_pos.1 hE
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G'.Adj a b := SimpleGraph.mem_edgeFinset.1 he
          obtain ⟨q⟩ := hconn' v a
          cases q with
          | nil => exact ⟨b, hab⟩
          | cons hadj _ => exact ⟨_, hadj⟩
      obtain ⟨w, hvw⟩ := hex_nb
      have hsum := hvizing v w hvw
      have hw_le : G'.degree w ≤ 2 := h2 ▸ G'.degree_le_maxDegree w
      omega
    exact list_colorable_of_two_regular G' hconn' hreg hbridge L'
      (fun e he => (hsize' e he).trans h2) (by omega)
  · by_cases h3' : G'.maxDegree = 3
    · exact h3 V' G' hconn' h3' hnot' hcrit'
        (fun u v huv => by have := hvizing u v huv; omega)
        hbridge L' (fun e he => (hsize' e he).trans h3')
        hpal_lt' (by omega) hco'
        (by rw [h3'] at hcount'; simpa [Nat.mul_assoc] using hcount')
    · exact h4 V' G' hconn' (by omega) hnot' hcrit' hvizing hbridge L'
        hsize' hpal_lt' hpal_gt' hco' hcount'

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H2_R1
