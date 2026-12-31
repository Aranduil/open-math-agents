import OMAReductions.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R2_H2_R1_H2_R1

-- Problem: wp-negami-s-conjecture-on-projective-plane-embeddings-of-graphs-with-planar-covers.R2.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: #400551 (the parent reduction by @qixingyiguan).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400551

open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers
open Set

private theorem restrictDrawing {W X : Type*} [TopologicalSpace X]
    (H : SimpleGraph W) (S : Set W) (drawing : Embeds (X := X) H) :
    Embeds (X := X) (H.induce S) := by
  obtain ⟨p, arc, properties, separate⟩ := drawing
  have mapEdge (a : Sym2 S) (ha : a ∈ (H.induce S).edgeSet) :
      Sym2.map (Subtype.val : S → W) a ∈ H.edgeSet := by
    revert ha
    induction a using Sym2.inductionOn with
    | _ v w =>
      intro ha
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at ha
      exact ha
  let edge : (H.induce S).edgeSet → H.edgeSet :=
    fun e => ⟨Sym2.map (Subtype.val : S → W) e.val, mapEdge e.val e.property⟩
  have edgeInj : Function.Injective edge := by
    intro e f hef
    apply Subtype.ext
    apply Sym2.map.injective (Subtype.val_injective : Function.Injective (Subtype.val : S → W))
    exact congrArg (fun a : H.edgeSet => a.val) hef
  let q : S ↪ X :=
    ⟨fun v => p v.val, fun _ _ h => Subtype.ext (p.injective h)⟩
  have memLift (e : (H.induce S).edgeSet) (w : S) :
      w.val ∈ (edge e).val ↔ w ∈ e.val := by
    change w.val ∈ Sym2.map (Subtype.val : S → W) e.val ↔ w ∈ e.val
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨v, hv, heq⟩
      have hvw : v = w := Subtype.ext heq
      simpa only [hvw] using hv
    · intro hw
      exact ⟨w, hw, rfl⟩
  have endpoints (e : (H.induce S).edgeSet) :
      p '' {v : W | v ∈ (edge e).val} = q '' {w : S | w ∈ e.val} := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      change v ∈ Sym2.map (Subtype.val : S → W) e.val at hv
      obtain ⟨w, hw, heq⟩ := Sym2.mem_map.mp hv
      refine ⟨w, hw, ?_⟩
      change p w.val = p v
      rw [heq]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.val, (memLift e w).mpr hw, rfl⟩
  refine ⟨q, fun e => arc (edge e), ?_, ?_⟩
  · intro e
    obtain ⟨cont, inj, ends, avoids⟩ := properties (edge e)
    refine ⟨cont, inj, ends.trans (endpoints e), ?_⟩
    intro y hy
    obtain ⟨w, hw⟩ := hy.2
    have onVertex : y ∈ range p := ⟨w.val, hw⟩
    rw [← endpoints e]
    exact avoids ⟨hy.1, onVertex⟩
  · intro e f hef y hy
    have hne : edge e ≠ edge f := fun h => hef (edgeInj h)
    obtain ⟨v, hv, rfl⟩ := separate (edge e) (edge f) hne hy
    have hve : v ∈ Sym2.map (Subtype.val : S → W) e.val := hv.1
    obtain ⟨w, hw, heq⟩ := Sym2.mem_map.mp hve
    have hwf : w.val ∈ (edge f).val := by
      rw [heq]
      exact hv.2
    refine ⟨w, ⟨hw, (memLift f w).mp hwf⟩, ?_⟩
    change p w.val = p v
    rw [heq]

theorem OMA.solution :
    OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R2_H2_R1_H2_R1.H1 := by
  intro W _ H S drawing
  exact restrictDrawing H S drawing
