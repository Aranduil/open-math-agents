import OMAReductions.R_opg_partitioning_planar_digraphs_R1_H4_R1
import Mathlib

/-!
A proper two-coloring off a vertex set can be extended when the direct arcs
and the length-two shortcuts through its complement obey the conditions below.
In particular, a graph that becomes bipartite after deleting two vertices has
an acyclic two-coloring under any orientation. The two deleted vertices can
be assigned different colors, so the only potential monochromatic return
through one of them is a digon.
-/

namespace OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H2_R1

open OMA.S_opg_partitioning_planar_digraphs Relation

private lemma acyclic_of_shortcuts {V : Type} {G : Digraph V} (ho : IsOriented G)
    (h : ∃ (S : Set V) (c : V → Fin 2),
           (∀ x y, x ∉ S → y ∉ S → G.Adj x y → c x ≠ c y) ∧
           (∀ x y, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y) ∧
           (∀ x y z, x ∈ S → y ∉ S → z ∈ S → x ≠ z → G.Adj x y → G.Adj y z →
             c x = c z → c x ≠ c y)) :
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i} := by
  classical
  obtain ⟨S, c, hout, hin, hshort⟩ := h
  refine ⟨c, fun i v _ hcycle => ?_⟩
  let R := fun x y => c x = i ∧ c y = i ∧ G.Adj x y
  change TransGen R v v at hcycle
  have hcross {x y : V} (he : R x y) : x ∈ S ↔ y ∉ S := by
    rcases he with ⟨hx, hy, hxy⟩
    constructor
    · intro hxs hys
      exact hin x y hxs hys hxy (hx.trans hy.symm)
    · intro hys
      by_contra hxs
      exact hout x y hxs hys hxy (hx.trans hy.symm)
  have htwo {x y z : V} (hxs : x ∈ S) (hxy : R x y) (hyz : R y z) : False := by
    have hy := (hcross hxy).mp hxs
    have hz : z ∈ S := by
      by_contra hz
      exact hy ((hcross hyz).mpr hz)
    by_cases hxz : x = z
    · subst z
      exact ho x y hxy.2.2 hyz.2.2
    · exact hshort x y z hxs hy hz hxz hxy.2.2 hyz.2.2
        (hxy.1.trans hyz.2.1.symm) (hxy.1.trans hxy.2.1.symm)
  have hreturn {x : V} (hx : x ∈ S) (hc : TransGen R x x) : False := by
    obtain ⟨y, hxy, hrest⟩ := TransGen.head'_iff.mp hc
    rcases hrest.cases_head with hy | ⟨z, hyz, _⟩
    · exact (hcross hxy).mp hx (hy ▸ hx)
    · exact htwo hx hxy hyz
  by_cases hv : v ∈ S
  · exact hreturn hv hcycle
  · obtain ⟨y, hvy, hrest⟩ := TransGen.head'_iff.mp hcycle
    have hy : y ∈ S := by
      by_contra hy
      exact hv ((hcross hvy).mpr hy)
    rcases hrest.cases_head with heq | ⟨z, hyz, htail⟩
    · exact hv (heq ▸ hy)
    · exact hreturn hy ((TransGen.head' hyz htail).tail hvy)

/-- A proper two-coloring after deleting any two vertices yields the shortcut
condition. The vertices may coincide, which also covers deletion of one vertex. -/
lemma shortcuts_of_delete_pair {V : Type} {G : Digraph V} (ho : IsOriented G)
    (a b : V) (f : V → Fin 2)
    (hf : ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b → G.Adj x y → f x ≠ f y) :
    ∃ (S : Set V) (c : V → Fin 2),
      (∀ x y, x ∉ S → y ∉ S → G.Adj x y → c x ≠ c y) ∧
      (∀ x y, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y) ∧
      (∀ x y z, x ∈ S → y ∉ S → z ∈ S → x ≠ z → G.Adj x y → G.Adj y z →
        c x = c z → c x ≠ c y) := by
  classical
  let S : Set V := {a, b}
  let c : V → Fin 2 := fun x => if x = a then 0 else if x = b then 1 else f x
  have hne (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : c x ≠ c y := by
    have hx' : x = a ∨ x = b := by simpa [S] using hx
    have hy' : y = a ∨ y = b := by simpa [S] using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact (hxy rfl).elim
    · simp [c, hxy.symm]
    · simp [c, hxy]
    · exact (hxy rfl).elim
  refine ⟨S, c, ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    have hx' : x ≠ a ∧ x ≠ b := by simpa [S] using hx
    have hy' : y ≠ a ∧ y ≠ b := by simpa [S] using hy
    simpa [c, hx'.1, hx'.2, hy'.1, hy'.2] using hf x y hx'.1 hx'.2 hy'.1 hy'.2 hxy
  · intro x y hx hy hxy
    apply hne x y hx hy
    rintro rfl
    exact ho x x hxy hxy
  · intro x y z hx _ hz hxz _ _ he
    exact (hne x z hx hz hxz he).elim

/-- The residual case with a proper three-coloring of the underlying graph. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V),
    7 ≤ Fintype.card V →
    IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
    (∀ u v, ReflTransGen G.Adj u v) →
    (∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v, ∃ a b, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) →
    (¬ ∃ c : V → Fin 2, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj w u) →
    (¬ (∃ (S : Set V) (c : V → Fin 2),
          (∀ x y, x ∉ S → y ∉ S → G.Adj x y → c x ≠ c y) ∧
          (∀ x y, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y) ∧
          (∀ x y z, x ∈ S → y ∉ S → z ∈ S → x ≠ z → G.Adj x y → G.Adj y z →
            c x = c z → c x ≠ c y))) →
    (∃ c : V → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i}

/-- The residual case without a proper three-coloring of the underlying graph. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V),
    7 ≤ Fintype.card V →
    IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
    (∀ u v, ReflTransGen G.Adj u v) →
    (∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v, ∃ a b, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) →
    (¬ ∃ c : V → Fin 2, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj w u) →
    (¬ (∃ (S : Set V) (c : V → Fin 2),
          (∀ x y, x ∉ S → y ∉ S → G.Adj x y → c x ≠ c y) ∧
          (∀ x y, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y) ∧
          (∀ x y z, x ∈ S → y ∉ S → z ∈ S → x ≠ z → G.Adj x y → G.Adj y z →
            c x = c z → c x ≠ c y))) →
    (¬ ∃ c : V → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i}

theorem main : H1 → H2 → OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1.H2 := by
  intro h1 h2 V inst G hn ho hp hs hout hin hb ht
  by_cases hsc : ∃ (S : Set V) (c : V → Fin 2),
                   (∀ x y, x ∉ S → y ∉ S → G.Adj x y → c x ≠ c y) ∧
                   (∀ x y, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y) ∧
                   (∀ x y z, x ∈ S → y ∉ S → z ∈ S → x ≠ z → G.Adj x y → G.Adj y z →
                     c x = c z → c x ≠ c y)
  · exact acyclic_of_shortcuts ho hsc
  · by_cases h3 : ∃ c : V → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v
    · exact h1 V G hn ho hp hs hout hin hb ht hsc h3
    · exact h2 V G hn ho hp hs hout hin hb ht hsc h3

end OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H2_R1
