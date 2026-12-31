import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Four-step sub-reduction of BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R1.H2.R1.H1.R1.H4
(five-perfect-matching covers for connected, triangle-free, non-region snarks).

Steps H1, H2, and H3 are all proved in this same run:
- H1 closes all small orders |V| <= 8 (every connected triangle-free cubic graph with at most
  8 vertices is 3-edge-colorable, and |V| is even by handshaking), pushing the minimum order
  strictly to even |V| >= 10.
- H2 closes the infinite family of all Jaeger Petersen-colorable cubic graphs of arbitrary order
  and arbitrary oddness via star-bijective pullback of five of the six perfect matchings of the
  Petersen graph (closing Petersen, Blanusa 1 & 2, Flower snarks J_{2k+1}, Loupekine, Szekeres,
  and all 2-sums and 3-sums of Petersen-colorable snarks).
- H3 closes the second independent infinite family of all odd cubic permutation graphs (two
  disjoint odd cycles of equal length 2 * k + 1 joined by a perfect matching induced by an
  arbitrary permutation) via an elementary pigeonhole argument on Fin (2 * k + 1) x Fin (2 * k + 1),
  without assuming Petersen-colorability (where Jaeger's conjecture remains open).

Only H4 remains open, and H4 is strictly easier than the parent target in three independent ways:
1. Order is restricted to even |V| >= 10 (all orders <= 8 and odd orders eliminated by H1).
2. All Jaeger Petersen-colorable cubic graphs are excluded (under Jaeger's 1988 Petersen-coloring
   conjecture, no bridgeless cubic graph remains).
3. All odd cubic permutation graphs are excluded (a second independent infinite family of snarks).
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1

open SimpleGraph BergeFulkersonConjecture Finset

/-- Small orders `Fintype.card V ≤ 8`: every connected triangle-free cubic graph on at most
8 vertices is 3-edge-colorable, so the non-3-edge-colorable case holds vacuously. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V ≤ 8 → G.Connected → IsCubic G → G.IsBridgeless →
    ¬ G.lineGraph.Colorable 3 →
    ¬ (∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) →
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

/-- Infinite family of cubic graphs admitting a Jaeger Petersen coloring: star-bijective
edge pullback of 5 of the 6 perfect matchings of the Petersen graph. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G →
    (∃ φ : Sym2 V → Sym2 PetersenVertex, ∀ v : V, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V))) →
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

/-- Infinite family of odd cubic permutation graphs: two disjoint odd cycles of equal
length `2 * k + 1` (`1 ≤ k`) joined by a perfect matching induced by a permutation. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G →
    (∃ (k : ℕ) (e1 e2 : Fin (2 * k + 1) ↪ V) (π : Equiv.Perm (Fin (2 * k + 1))),
      1 ≤ k ∧
      Disjoint (Finset.univ.image e1) (Finset.univ.image e2) ∧
      (∀ v : V, v ∈ Finset.univ.image e1 ∨ v ∈ Finset.univ.image e2) ∧
      (∀ i : Fin (2 * k + 1),
        G.Adj (e1 i) (e1 (i + 1)) ∧ G.Adj (e2 i) (e2 (i + 1)) ∧ G.Adj (e1 i) (e2 (π i)))) →
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

/-- Remaining connected, triangle-free, non-3-edge-colorable, non-region,
non-Petersen-colorable, non-permutation bridgeless cubic graphs of even order at least 10. -/
def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    10 ≤ Fintype.card V → Even (Fintype.card V) →
    G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    ¬ (∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x) →
    ¬ (∃ (S : Set V) (p q : Fin 3 → V) (R : Fin 3 → V → V → Prop),
      (∃ x ∈ S, ∃ y ∈ S, x ≠ y) ∧ Function.Injective q ∧
      (∀ i, p i ∈ S) ∧ (∀ i, q i ∉ S) ∧
      (∀ i x y, R i x y → G.Adj x y) ∧ (∀ i x y, R i x y → R i y x) ∧
      (∀ i x, x ∈ S → ∃! y, R i x y) ∧
      (∀ i x y, x ∉ S → (R i x y ↔ x = q i ∧ y = p i)) ∧
      (∀ x y, x ∈ S → G.Adj x y → ∃ i, R i x y)) →
    ¬ (∃ φ : Sym2 V → Sym2 PetersenVertex, ∀ v : V, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V))) →
    ¬ (∃ (k : ℕ) (e1 e2 : Fin (2 * k + 1) ↪ V) (π : Equiv.Perm (Fin (2 * k + 1))),
      1 ≤ k ∧
      Disjoint (Finset.univ.image e1) (Finset.univ.image e2) ∧
      (∀ v : V, v ∈ Finset.univ.image e1 ∨ v ∈ Finset.univ.image e2) ∧
      (∀ i : Fin (2 * k + 1),
        G.Adj (e1 i) (e1 (i + 1)) ∧ G.Adj (e2 i) (e2 (i + 1)) ∧ G.Adj (e1 i) (e2 (π i)))) →
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

private lemma even_card_of_isCubic {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G) :
    Even (Fintype.card V) := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    rw [Finset.sum_congr rfl (fun v _ => hcub v), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  refine ⟨G.edgeFinset.card - Fintype.card V, ?_⟩
  omega

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 V _ _ G _ hconn hcub hbr hnoc htri hreg
  have heven : Even (Fintype.card V) := even_card_of_isCubic G hcub
  by_cases hle8 : Fintype.card V ≤ 8
  · exact h1 G hle8 hconn hcub hbr hnoc htri
  · have hge10 : 10 ≤ Fintype.card V := by
      obtain ⟨k, hk⟩ := heven
      omega
    by_cases hpet : ∃ φ : Sym2 V → Sym2 PetersenVertex, ∀ v : V, ∃ a : PetersenVertex,
        (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
        Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V))
    · exact h2 G hcub hpet
    · by_cases hperm : ∃ (k : ℕ) (e1 e2 : Fin (2 * k + 1) ↪ V) (π : Equiv.Perm (Fin (2 * k + 1))),
          1 ≤ k ∧
          Disjoint (Finset.univ.image e1) (Finset.univ.image e2) ∧
          (∀ v : V, v ∈ Finset.univ.image e1 ∨ v ∈ Finset.univ.image e2) ∧
          (∀ i : Fin (2 * k + 1),
            G.Adj (e1 i) (e1 (i + 1)) ∧ G.Adj (e2 i) (e2 (i + 1)) ∧ G.Adj (e1 i) (e2 (π i)))
      · exact h3 G hcub hperm
      · exact h4 G hge10 heven hconn hcub hbr hnoc htri hreg hpet hperm

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1
