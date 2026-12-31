-- corrects: arxiv-2203.04664
import Mathlib

/-!
https://arxiv.org/abs/2203.04664
Credit: corrected version by @pankajarm (former edition by @kaceymon).

The former edition proved the perpendicular-bisector criterion for a fixed
drawing of a tree (Proposition 2.1). It left open the classification of the
trees admitting such a drawing.

Stated here: For every finite simple tree, a Euclidean greedy drawing exists
if and only if the following combinatorial test succeeds. Positions lie in
the real plane. For every ordered pair of distinct vertices the first must
have a neighbor strictly closer to the second. This forces distinct positions.
The one-vertex tree is included.

Choose a vertex r. A child is a neighbor farther from r in graph distance.
Label every vertex below r by the shape of the branch entered from its parent.
At each such vertex, the child labels in some order must give the vertex label
by Grow. A leaf gives A and a vertex with one child transmits its label.
B counts triples along a caterpillar. C counts quadruples and the trailing
triples after the last quadruple. D and E have a joint with two B branches
in increasing order of their counts. E adds a path at that joint. The last
index on D and E counts quadruples on the stem. The rules generate positive
B indices, positive last indices on C and positive joint counts on D and E.

At r use Center on the list of child labels. The rational weights are dyadic
counts determined by these indices, with a path worth 192. For three or four
children the total must exceed 192 times the number of children less two.
For five children the rule depends on the number of paths. With exactly one
path the other four must match one of the eleven rows in some order. The
first three are B branches subject to index bounds, and the fourth must meet
the stated weight test. For zero, two or three paths use the indicated total
bounds. Four or five paths always work. The test accepts if some choice of
r and labels works. This includes the maximum-degree-five question and gives
the classification for all finite trees.

Not stated here: the running time of an implementation, which is an algorithmic
corollary, and the separate pseudo-tree result, which concerns graphs with a
cycle outside the catalogue question.

Earlier work. Hiroyuki Miyata and Reiya Nosaka, Complete combinatorial
characterization of greedy-drawable trees, arXiv:2203.04664v2 (2023),
Propositions 3.2 and 4.1, Theorem 5.1 and Proposition 5.2, classify the
rooted branches and the allowed combinations for degrees at most four and
for degree five. The recursive test uses their Tables 5 and 6. Martin
Nöllenburg and Roman Prutkin, Euclidean Greedy Drawings of Trees (2017),
Theorem 4.4 and Lemmas 3.1–3.6 and 4.5–4.10, give the opening-angle
recursion, the wheel criterion and the earlier cases.

Upstream, @unbowedgod published the half-plane statement in #137705
(2026-11-30, merged 2026-12-02) and a proof in #137709 (2026-11-30).
Parent proof submissions were also made by @yongukpark #185602, @xor2k
#185626 and @AndrewG179 #185476 (2026-12-02), @mjkang-estrella #190636
and @tnr00071 #192913 (2026-12-04), @rongou #198193 (2026-12-05),
@kaceymon #205476 (merged 2026-12-06) and @mrmario2202 #225980
(2026-12-08, shortening attempt). @CydeWeys identified the scope mismatch
in #197438 (2026-12-05), confirmed there by @mradon1337 (2026-12-05)
and @jswiergo (2026-12-06). The review flag was recorded 2026-12-13.
The mathematical result is already published. Only the Lean statement and
its Lean proof are claimed here.
-/

namespace OMA.S_arxiv_2203_04664_c2

open SimpleGraph

inductive Shape where
  | a
  | b (k : ℕ)
  | c (k n : ℕ)
  | d (k l n : ℕ)
  | e (k l n : ℕ)
  deriving DecidableEq

inductive Grow : List Shape → Shape → Prop where
  | leaf : Grow [] .a
  | unary (s : Shape) : Grow [s] s
  | fork : Grow [.a, .a] (.b 1)
  | triple : Grow [.a, .a, .a] (.c 0 1)
  | longB (k : ℕ) : Grow [.a, .b k] (.b (k + 1))
  | startC (k : ℕ) : Grow [.a, .a, .b k] (.c k 1)
  | keepC (k n : ℕ) : Grow [.a, .c k n] (.c k n)
  | longC (k n : ℕ) : Grow [.a, .a, .c k n] (.c k (n + 1))
  | jointD (k l : ℕ) (h : k ≤ l) : Grow [.b k, .b l] (.d k l 0)
  | jointE (k l : ℕ) (h : k ≤ l) : Grow [.a, .b k, .b l] (.e k l 0)
  | keepD (k l n : ℕ) : Grow [.a, .d k l n] (.d k l n)
  | longD (k l n : ℕ) : Grow [.a, .a, .d k l n] (.d k l (n + 1))
  | keepE (k l n : ℕ) : Grow [.a, .e k l n] (.e k l n)
  | longE (k l n : ℕ) : Grow [.a, .a, .e k l n] (.e k l (n + 1))

def weight : Shape → ℚ
  | .a => 192
  | .b k => 96 + 64 / 2 ^ k
  | .c k n => (if k = 0 then 128 else 96 + 64 / 2 ^ k) / 2 ^ n
  | .d k l n => (64 / 2 ^ k + 64 / 2 ^ l) / 2 ^ n
  | .e k l n => (48 / 2 ^ k + 32 / 2 ^ l) / 2 ^ n

def row (i j k : ℕ) (z : Shape) : Prop :=
  (i ≤ 1 ∧ j ≤ 1 ∧ k ≤ 1 ∧ 36 ≤ weight z) ∨
  (i ≤ 1 ∧ j ≤ 1 ∧ k ≤ 2 ∧ 48 ≤ weight z) ∨
  (i ≤ 1 ∧ j ≤ 1 ∧ k ≤ 3 ∧ 50 ≤ weight z) ∨
  (i ≤ 1 ∧ j ≤ 1 ∧ k ≤ 4 ∧ 52 ≤ weight z) ∨
  (i ≤ 1 ∧ j ≤ 1 ∧ 56 ≤ weight z) ∨
  (i ≤ 1 ∧ j ≤ 2 ∧ k ≤ 4 ∧ 64 ≤ weight z) ∨
  (i ≤ 1 ∧ 96 < weight z) ∨
  (i ≤ 2 ∧ j ≤ 3 ∧ 96 < weight z) ∨
  (i ≤ 2 ∧ j ≤ 4 ∧ k ≤ 4 ∧ 96 < weight z) ∨
  (i ≤ 2 ∧ j ≤ 4 ∧ k ≤ 5 ∧ 98 ≤ weight z) ∨
  (i ≤ 3 ∧ j ≤ 3 ∧ k ≤ 3 ∧ 97 ≤ weight z)

def Center (s : List Shape) : Prop :=
  let a := s.count Shape.a
  let total := (s.map weight).sum
  s.length ≤ 2 ∨
  (3 ≤ s.length ∧ s.length ≤ 4 ∧ 192 * ((s.length - 2 : ℕ) : ℚ) < total) ∨
  (s.length = 5 ∧
    ((a = 0 ∧ 576 < total) ∨
     (a = 1 ∧ ∃ (i j k : ℕ) (z : Shape),
       s.Perm [.a, .b i, .b j, .b k, z] ∧ row i j k z) ∨
     (a = 2 ∧ 640 < total) ∨
     (a = 3 ∧ 704 < total) ∨ 4 ≤ a))

noncomputable def children {V : Type} [Fintype V] (G : SimpleGraph V)
    (r : V) (f : V → Shape) (v : V) : List Shape := by
  classical
  exact ((G.neighborFinset v).filter (fun u => G.dist r v < G.dist r u)).toList.map f

def Recognized {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (r : V) (f : V → Shape), Center (children G r f r) ∧
    ∀ v, v ≠ r → ∃ s, (children G r f v).Perm s ∧ Grow s (f v)

def Drawable {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ p : V → EuclideanSpace ℝ (Fin 2), ∀ s t, s ≠ t →
    ∃ u, G.Adj s u ∧ dist (p u) (p t) < dist (p s) (p t)

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.IsTree → (Drawable G ↔ Recognized G) := by
  sorry

end OMA.S_arxiv_2203_04664_c2
