import OMAReductions.R_wpc_graph_isomorphism_in_p_R1
import Mathlib.Data.Nat.Sqrt

namespace OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R2

open OMA.S_wpc_graph_isomorphism_in_p

/-- A uniform conversion into the robust class. On equal-order inputs it
preserves isomorphism and gives yes instances a square-root motion witness. -/
def H1 : Prop :=
  ∃ f : FiniteGraph → FiniteGraph,
    (∀ g,
      (∀ u, 2*(Nat.card ((f g).graph.neighborSet u)+1) = (f g).n) ∧
      (∀ u v, ∃ p : (f g).graph.Walk u v, p.length ≤ 3) ∧
      Nonempty ((⊤ : SimpleGraph (Fin (3*(f g).n/8))) ↪g (f g).graph) ∧
      ∀ D : Finset (Fin (f g).n), D.card < (f g).n/32 →
        ((f g).graph.induce {v | v ∉ D}).Connected) ∧
    (∀ g h, g.n = h.n → (f g).n = (f h).n ∧
      isIsomorphic (f g,f h) = isIsomorphic (g,h) ∧
      (isIsomorphic (g,h) = true → ∃ e : (f g).graph ≃g (f h).graph,
        Nat.card {u : Fin (f g).n // (e u).val ≠ u.val} ≤ Nat.sqrt (f g).n)) ∧
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeGraphPair
      (fun p => (f p.1,f p.2))) ∧
    ∀ a : FiniteGraph × FiniteGraph → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) →
      Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool
        (fun p => decide (p.1.n = p.2.n) && a (f p.1,f p.2)))

/-- A robust-graph gap solver accepts every pair with a small-motion
isomorphism and rejects every nonisomorphic pair of equal order. -/
def H2 : Prop :=
  ∃ a : FiniteGraph × FiniteGraph → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool a) ∧
    ∀ g h : FiniteGraph, g.n = h.n →
      (∀ u, 2*(Nat.card (g.graph.neighborSet u)+1) = g.n) →
      (∀ u, 2*(Nat.card (h.graph.neighborSet u)+1) = h.n) →
      (∀ u v, ∃ p : g.graph.Walk u v, p.length ≤ 3) →
      (∀ u v, ∃ p : h.graph.Walk u v, p.length ≤ 3) →
      Nonempty ((⊤ : SimpleGraph (Fin (3*g.n/8))) ↪g g.graph) →
      Nonempty ((⊤ : SimpleGraph (Fin (3*h.n/8))) ↪g h.graph) →
      (∀ D : Finset (Fin g.n), D.card < g.n/32 → (g.graph.induce {v | v ∉ D}).Connected) →
      (∀ D : Finset (Fin h.n), D.card < h.n/32 → (h.graph.induce {v | v ∉ D}).Connected) →
      ((∃ e : g.graph ≃g h.graph, Nat.card {u : Fin g.n // (e u).val ≠ u.val} ≤
        Nat.sqrt g.n) → a (g,h) = true) ∧
      (isIsomorphic (g,h) = false → a (g,h) = false)

theorem main : H1 → H2 → OMA.R_wpc_graph_isomorphism_in_p_R1.H2 := by
  rintro ⟨f, shape, reflects, _, compose⟩ ⟨a, machine, correct⟩
  refine ⟨fun p => decide (p.1.n = p.2.n) && a (f p.1,f p.2),compose a machine,?_⟩
  intro g h _ _ _ _ _ _ _ _
  by_cases same : g.n = h.n
  · obtain ⟨size,reflect,small⟩ := reflects g h same
    obtain ⟨gr,gw,gc,gd⟩ := shape g
    obtain ⟨hr,hw,hc,hd⟩ := shape h
    have ans := correct (f g) (f h) size gr hr gw hw gc hc gd hd
    simp only [same,decide_true]
    cases yes : isIsomorphic (g,h)
    · exact ans.2 (reflect.trans yes)
    · exact ans.1 (small yes)
  · have no : ¬ Nonempty (g.graph ≃g h.graph) := fun ⟨e⟩ =>
      same (by simpa using e.card_eq)
    simp [same, isIsomorphic, no]

end OMA.R_wpc_graph_isomorphism_in_p_R1_H2_R2
