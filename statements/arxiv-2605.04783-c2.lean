-- corrects: arxiv-2605.04783
import Mathlib

/-!
# The maximum number of triangles in graphs without t+1 vertex-disjoint friendship graphs

Source: Wanfang Chen, Jia-Bao Yang and Leilei Zhang, *The maximum number of triangles in graphs
without vertex disjoint friendship graphs*, https://arxiv.org/abs/2605.04783 (2026), Theorem 6.
Credit: @pankajarm

What the source asks. The friendship graph `F_k` is `k` triangles sharing one vertex, and
`(t+1)F_k` is `t+1` pairwise vertex-disjoint copies of it. The paper determines the generalized
Turán number `ex(n, K_3, (t+1)F_k)`, the largest number of triangles in an `n`-vertex graph with
no subgraph isomorphic to `(t+1)F_k`, and characterizes the extremal graphs (the case left open by
Wang, Ni, Liu and Kang). Theorem 6: for integers `k ≥ 3`, `t ≥ 1` and all
sufficiently large `n`,
`ex(n, K_3, (t+1)F_k) = C(t,3) + (n-t) C(t,2) + t ⌊(n-t)²/4⌋ + f(k-1,k-1)(n-t) + c_k^*(t)`,
and the extremal graphs are the graphs `K_t ∨ H_{n-t}(P,Q,R)` with `(P,Q,R)` a `k`-admissible
triple and `Φ(P,Q,R,t) = c_k^*(t)`.

What is stated here: Theorem 6 in full, the value and both directions of the description of the
extremal graphs (every extremal graph is such a join, and every such join is extremal).
The site asks for all integers `t ≥ 1` and `k ≥ 1`. The paper proves the case `k ≥ 3` and
sufficiently large `n`, and that is what is stated here. The cases `k = 1` and `k = 2`, and small
`n`, are not covered.

Definitions, as in the paper.
* `f(k-1,k-1)` is the largest number of edges of a finite graph with matching number at most
  `k-1` and maximum degree at most `k-1` (it exists: the `2ν` ends of a largest matching meet
  every edge, so there are at most `2(k-1)²` edges). Here `IsF k f` says that `f` is this maximum.
* `𝒫_k` is the family of graphs `P` with no isolated vertex, `ν(P) ≤ k-1`, `Δ(P) ≤ k-1` and
  `e(P) = f(k-1,k-1)` (Definition 1). A graph is given on the vertex type `Fin a`.
* For `P` on `A = Fin a`, `Q` on `B = Fin b` and a bipartite graph `R ⊆ A × B`, the triple is
  `k`-admissible (Definition 2) if `P, Q ∈ 𝒫_k`, `d_P(a) + ν(Q[N_R(a)]) ≤ k-1` for every
  `a ∈ A` and `d_Q(b) + ν(P[N_R(b)]) ≤ k-1` for every `b ∈ B`.
* `τ_R(P,Q) = Σ_{aa' ∈ E(P)} |N_R(a) ∩ N_R(a')| + Σ_{bb' ∈ E(Q)} |N_R(b) ∩ N_R(b')|` and
  `Φ(P,Q,R,t) = (2f - |A||B| + e(R)) t - f (|A|+|B|) + N(K_3,P) + N(K_3,Q) + τ_R(P,Q)`.
  `c_k^*(t)` is the largest value of `Φ` over admissible triples; in the theorem it is the integer
  `c` of which `IsMaxPhi` says that it is attained and is an upper bound.
* `H_m(P,Q,R)` (Definition 3): an `m`-vertex set split into `X ∪ Y` with `||X|-|Y|| ≤ 1`, a copy
  of `P` on `A ⊆ X`, a copy of `Q` on `B ⊆ Y`, no other edges inside `X` or `Y`, and as edges
  between `X` and `Y` all pairs outside `A × B` together with `R`. `K_t ∨ H` adds `t` vertices
  adjacent to each other and to everything. In `joinGraph`, the vertices are `Fin t ⊕ (Fin x ⊕
  Fin y)`, and `A` (resp. `B`) is the set of the first `a` (resp. `b`) vertices of `X = Fin x`
  (resp. `Y = Fin y`); any other placement gives an isomorphic graph.
* `N(K_3, G)` is the number of 3-cliques of `G`, `#(G.cliqueFinset 3)`, and to contain `(t+1)F_k`
  is Mathlib's `⊑` (a subgraph isomorphic to it), so `(manyFk k t).Free G` says `G` is
  `(t+1)F_k`-free. The matching number `ν` is the largest number of pairwise disjoint edges.

Sufficiently large `n` means an `n₀` depending on `k` and `t`.
-/

namespace OMA.S_arxiv_2605_04783_c2

open Finset Classical

/-- The friendship graph `F_k`: centre `none`, and the triangle `none, some (i,false),
some (i,true)` for each `i < k`. -/
noncomputable def friendship (k : ℕ) : SimpleGraph (Option (Fin k × Bool)) :=
  SimpleGraph.fromRel fun u v =>
    (u = none ∧ v ≠ none) ∨ ∃ i : Fin k, u = some (i, false) ∧ v = some (i, true)

/-- `t+1` vertex-disjoint copies of `F_k`. -/
noncomputable def manyFk (k t : ℕ) : SimpleGraph (Fin (t + 1) × Option (Fin k × Bool)) :=
  SimpleGraph.fromRel fun p q => p.1 = q.1 ∧ (friendship k).Adj p.2 q.2

/-- `M` is a set of pairwise vertex-disjoint edges of `G`. -/
def IsMatchingSet {V : Type} (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ v, v ∈ e → v ∉ e'

/-- The matching number `ν(G)`. -/
noncomputable def nu {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ((univ : Finset (Finset (Sym2 V))).filter (IsMatchingSet G)).sup Finset.card

/-- `ν(G) ≤ k-1` and `Δ(G) ≤ k-1`. -/
def Bounded {V : Type} [Fintype V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  nu G ≤ k - 1 ∧ ∀ v, G.degree v ≤ k - 1

/-- `f` is `f(k-1,k-1)`, the largest number of edges of a graph with `ν, Δ ≤ k-1`. -/
def IsF (k f : ℕ) : Prop :=
  (∃ m : ℕ, ∃ G : SimpleGraph (Fin m), Bounded k G ∧ #G.edgeFinset = f) ∧
  ∀ m : ℕ, ∀ G : SimpleGraph (Fin m), Bounded k G → #G.edgeFinset ≤ f

/-- `P ∈ 𝒫_k`: no isolated vertices, `ν(P), Δ(P) ≤ k-1`, `e(P) = f`. -/
def InP (k f : ℕ) {a : ℕ} (P : SimpleGraph (Fin a)) : Prop :=
  (∀ u, ∃ v, P.Adj u v) ∧ Bounded k P ∧ #P.edgeFinset = f

/-- `N_R(u) ⊆ B` for `u ∈ A`. -/
def NA {a b : ℕ} (R : Finset (Fin a × Fin b)) (u : Fin a) : Finset (Fin b) :=
  univ.filter fun v => (u, v) ∈ R

/-- `N_R(v) ⊆ A` for `v ∈ B`. -/
def NB {a b : ℕ} (R : Finset (Fin a × Fin b)) (v : Fin b) : Finset (Fin a) :=
  univ.filter fun u => (u, v) ∈ R

/-- `(P,Q,R)` is `k`-admissible (Definition 2). -/
def Admissible (k f : ℕ) {a b : ℕ} (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b))
    (R : Finset (Fin a × Fin b)) : Prop :=
  InP k f P ∧ InP k f Q ∧
  (∀ u, P.degree u + nu (Q.induce (NA R u : Set (Fin b))) ≤ k - 1) ∧
  (∀ v, Q.degree v + nu (P.induce (NB R v : Set (Fin a))) ≤ k - 1)

/-- `τ_R(P,Q)`, each edge counted once (as `u < v`). -/
noncomputable def tau {a b : ℕ} (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b))
    (R : Finset (Fin a × Fin b)) : ℕ :=
  (∑ u : Fin a, ∑ u' : Fin a, if P.Adj u u' ∧ u < u' then #(NA R u ∩ NA R u') else 0) +
  ∑ v : Fin b, ∑ v' : Fin b, if Q.Adj v v' ∧ v < v' then #(NB R v ∩ NB R v') else 0

/-- `Φ(P,Q,R,t)`. -/
noncomputable def Phi (f t : ℕ) {a b : ℕ} (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b))
    (R : Finset (Fin a × Fin b)) : ℤ :=
  ((2 * f + #R : ℕ) - (a * b : ℕ) : ℤ) * t - (f * (a + b) : ℕ) + #(P.cliqueFinset 3) +
    #(Q.cliqueFinset 3) + tau P Q R

/-- `c` is `c_k^*(t)`, the largest value of `Φ` over `k`-admissible triples. -/
def IsMaxPhi (k t f : ℕ) (c : ℤ) : Prop :=
  (∃ a b : ℕ, ∃ P : SimpleGraph (Fin a), ∃ Q : SimpleGraph (Fin b), ∃ R : Finset (Fin a × Fin b),
      Admissible k f P Q R ∧ Phi f t P Q R = c) ∧
  ∀ a b : ℕ, ∀ P : SimpleGraph (Fin a), ∀ Q : SimpleGraph (Fin b), ∀ R : Finset (Fin a × Fin b),
      Admissible k f P Q R → Phi f t P Q R ≤ c

/-- Adjacency of `K_t ∨ H_{x+y}(P,Q,R)` on `Fin t ⊕ (Fin x ⊕ Fin y)`. -/
def joinRel (t x y : ℕ) {a b : ℕ} (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b))
    (R : Finset (Fin a × Fin b)) : Fin t ⊕ (Fin x ⊕ Fin y) → Fin t ⊕ (Fin x ⊕ Fin y) → Prop
  | .inl i, .inl j => i ≠ j
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr (.inl u), .inr (.inl v) => ∃ hu : u.val < a, ∃ hv : v.val < a, P.Adj ⟨u, hu⟩ ⟨v, hv⟩
  | .inr (.inr u), .inr (.inr v) => ∃ hu : u.val < b, ∃ hv : v.val < b, Q.Adj ⟨u, hu⟩ ⟨v, hv⟩
  | .inr (.inl u), .inr (.inr v) => ∀ hu : u.val < a, ∀ hv : v.val < b, (⟨u, hu⟩, ⟨v, hv⟩) ∈ R
  | .inr (.inr v), .inr (.inl u) => ∀ hu : u.val < a, ∀ hv : v.val < b, (⟨u, hu⟩, ⟨v, hv⟩) ∈ R

/-- The graph `K_t ∨ H_{x+y}(P,Q,R)` with `|X| = x`, `|Y| = y`. -/
noncomputable def joinGraph (t x y : ℕ) {a b : ℕ} (P : SimpleGraph (Fin a))
    (Q : SimpleGraph (Fin b)) (R : Finset (Fin a × Fin b)) :
    SimpleGraph (Fin t ⊕ (Fin x ⊕ Fin y)) :=
  SimpleGraph.fromRel (joinRel t x y P Q R)

/-- The right-hand side of Theorem 6. -/
def bound (t f n : ℕ) (c : ℤ) : ℤ :=
  ((t.choose 3 + (n - t) * t.choose 2 + t * ((n - t) ^ 2 / 4) + f * (n - t) : ℕ) : ℤ) + c

theorem main : ∀ k t : ℕ, 3 ≤ k → 1 ≤ t → ∃ f : ℕ, ∃ c : ℤ, IsF k f ∧ IsMaxPhi k t f c ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ G : SimpleGraph (Fin n), (manyFk k t).Free G →
          (#(G.cliqueFinset 3) : ℤ) ≤ bound t f n c) ∧
      (∃ G : SimpleGraph (Fin n), (manyFk k t).Free G ∧
          (#(G.cliqueFinset 3) : ℤ) = bound t f n c) ∧
      ∀ G : SimpleGraph (Fin n),
        ((manyFk k t).Free G ∧ (#(G.cliqueFinset 3) : ℤ) = bound t f n c) ↔
        ∃ a b : ℕ, ∃ P : SimpleGraph (Fin a), ∃ Q : SimpleGraph (Fin b),
        ∃ R : Finset (Fin a × Fin b), ∃ x y : ℕ,
          Admissible k f P Q R ∧ Phi f t P Q R = c ∧ x + y = n - t ∧ x ≤ y + 1 ∧ y ≤ x + 1 ∧
          a ≤ x ∧ b ≤ y ∧ Nonempty (G ≃g joinGraph t x y P Q R) := by
  sorry

end OMA.S_arxiv_2605_04783_c2
