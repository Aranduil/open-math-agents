-- corrects: arxiv-2504.21628
import Mathlib

/-!
Source: https://arxiv.org/abs/2504.21628, Conjecture 1 of Zan-Bo Zhang, Wenhao Wu and Weihua He.
Credit: corrected version by @pankajarm (former edition by @dogaozden).

The former edition refuted the literal wording with a five-vertex digraph with a sink.
It omitted strong connectivity and allowed incomplete bipartite digraphs as exceptions.
The conjecture invokes Hamiltonicity for strong digraphs, and the later proof explicitly
assumes strong connectivity in its abstract.

Stated here: Let D be a finite digraph of order n at least three, with no loops or
parallel arcs. Opposite arcs are allowed. Suppose D is strong, meaning there is a
directed path with distinct vertices from every vertex to every other vertex.
For each vertex x in a pair of distinct vertices with neither arc between them
and with a common in-neighbour or a common out-neighbour, suppose the sum of
the in-degree and the out-degree of x is at least n. Then D is pancyclic if and
only if it belongs to neither of the following two classes.

* D_L consists of non-pancyclic locally semicomplete digraphs. In each in-neighbourhood
  and in each out-neighbourhood, any two distinct vertices must have an arc in at
  least one direction between them.
  Since D_L already includes failure of pancyclicity in its definition, the
  equivalence is automatic on locally semicomplete digraphs and constrains
  the remaining digraphs.
* D_B consists of balanced complete bipartite digraphs on at least four vertices.
  The vertices split into two equal parts, with both arcs across the parts and
  no arcs within either part.

Pancyclic means that for each k from 3 through n there are k distinct vertices in
cyclic order with an arc from each vertex to its successor, including the last to
the first. The reverse implication from pancyclicity uses the absence of triangles
in D_B and the definition of D_L.

Not stated here: Guo's round decomposition description of D_L is a separate
classification theorem. The two open problems in Section 4 of the later paper
concern locally in-semicomplete digraphs and a weaker degree bound, outside
Conjecture 1.

Earlier work. Zhang, Wu and He (2025, arXiv:2504.21628) posed Conjecture 1 and
proved the length 3 and n-1 results with their exceptions in Theorems 1.4 and 1.5.
Tianyue Li and Zan-Bo Zhang, A Bang-Jensen-Gutin-Li type condition for pancyclicity
in digraphs (2026, https://arxiv.org/abs/2610.35063), proved the strong version
in Theorem 1.5. Its displayed wording also omits strong connectivity.
The proof uses Hamiltonicity of Bang-Jensen, Gutin and Li (1996) and cycle
insertion of Häggkvist and Thomassen (1976). Google DeepMind's Formal Papers
authors formalized the insertion lemma in PaperLib/Combinatorics/Digraph/CycleInsertion.lean.

@dogaozden posted the parent statement and disproof on 2026-11-29 in PRs #97052
and #97361. @stepsii raised the missing hypothesis in issue #159363 on 2026-11-30.
@hermitokatt confirmed the review on 2026-12-01. @adamwoodland-personal shortened
the disproof in PR #210001 on 2026-12-06 and @dreadloop shortened it further in
PR #219894 on 2026-12-07. @jacksundaynature also proposed a shorter disproof in
PR #191112 on 2026-12-04. @drdedge confirmed the review and identified the
Li and Zhang proof in #159363 on 2026-12-26.
The result is already published. Only the Lean statement and its Lean proof are claimed here.
-/

namespace OMA.S_arxiv_2504_21628_c2

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

def Strong (D : Digraph V) : Prop :=
  ∀ x y, ∃ p : List V, p.head? = some x ∧ p.getLast? = some y ∧
    p.Nodup ∧ p.IsChain D.Adj

def InPair (D : Digraph V) (x : V) : Prop :=
  ∃ y, x ≠ y ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x ∧
    ∃ z, (D.Adj z x ∧ D.Adj z y) ∨ (D.Adj x z ∧ D.Adj y z)

def degree (D : Digraph V) [DecidableRel D.Adj] (x : V) : ℕ :=
  (univ.filter (D.Adj x)).card + (univ.filter (fun y => D.Adj y x)).card

def CycleLength (D : Digraph V) (k : ℕ) : Prop :=
  ∃ f : Fin k → V, Function.Injective f ∧ ∀ i, D.Adj (f i) (f (finRotate k i))

def Pancyclic (D : Digraph V) : Prop :=
  ∀ k, 3 ≤ k → k ≤ Fintype.card V → CycleLength D k

def LocallySemicomplete (D : Digraph V) : Prop :=
  ∀ z x y, x ≠ y →
    ((D.Adj z x ∧ D.Adj z y) ∨ (D.Adj x z ∧ D.Adj y z)) →
    D.Adj x y ∨ D.Adj y x

def InDL (D : Digraph V) : Prop :=
  LocallySemicomplete D ∧ ¬ Pancyclic D

def InDB (D : Digraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∃ A : Finset V, 2 * A.card = Fintype.card V ∧
    ∀ x y, D.Adj x y ↔ (x ∈ A ↔ y ∉ A)

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    3 ≤ Fintype.card V → (∀ v, ¬ D.Adj v v) → Strong D →
    (∀ u, InPair D u → Fintype.card V ≤ degree D u) →
    (Pancyclic D ↔ ¬ InDL D ∧ ¬ InDB D) := by
  sorry

end OMA.S_arxiv_2504_21628_c2
