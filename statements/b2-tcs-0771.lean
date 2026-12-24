import Mathlib

/-!
# Polynomial-time computation of planar treewidth

Source: https://hexagonmath.org/2612.00702v1
Reference: TCS500 (https://vaclavrozhon.github.io/TCS500/),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupD/GraphTargets.lean#L30
Credit: @sbkoth

Open problem: is there a uniform deterministic polynomial-time algorithm that computes the exact
treewidth `tw(G)` of every finite simple planar graph `G` (given only as an adjacency-matrix
bitstring, with no planar embedding or tree decomposition supplied)?

Conventions:
* Finite simple graphs are Mathlib `SimpleGraph (Fin n)` (`n ≥ 0`).
* `IsPlanar G` requires an injective placement of vertices in `ℝ × ℝ` and continuous injective
  curves `[0, 1] → ℝ × ℝ` for each undirected edge `u < v` connecting its endpoints, avoiding
  all vertices in their interiors, and with distinct edges' open interiors pairwise disjoint.
* `TreeDecomp G` uses a nonempty finite Mathlib tree `T : SimpleGraph (Fin m)` (`0 < m`,
  `T.IsTree`) with bags `bag : Fin m → Finset (Fin n)` covering all vertices and edges such
  that for every `v : Fin n`, the induced subgraph on `{t | v ∈ bag t}` is connected.
* `tw G : ℤ` is `(sInf {k | ∃ D : TreeDecomp G, ∀ t, (D.bag t).card ≤ k} : ℤ) - 1`, giving
  `-1` for the empty graph (`n = 0`) and `0 ≤ tw G ≤ n - 1` for nonempty graphs.
* `encGraph G` writes `1^n 0` followed by the `n(n-1)/2` upper-triangular adjacency bits in
  lexicographic order of `(i, j)` with `i < j` (so `[false]` for `n = 0`).
* `binPM z` writes sign bit `false` for `z ≥ 0` or `true` for `z < 0`, followed by the
  standard MSB-first binary encoding of `|z|` (with `[false]` for `0`, no leading zeros for
  nonzero magnitudes; e.g., `binPM (-1) = [true, true]`).
* Polynomial-time computability (`PolyTime`) is modeled by Mathlib's
  `Turing.TM2ComputableInPolyTime` on `List Bool` with finite stack alphabets
  `∀ k, Finite (machine.tm.Γ k)` (which halts within a fixed polynomial in `|x|` on every
  binary input `x`, including malformed and nonplanar inputs).
* `main` states the affirmative answer. (A proof of either `main` or its negation resolves
  the problem.)
-/

namespace OMA.S_b2_tcs_0771

/-- A finite simple graph `G` on `Fin n` is planar if its vertices embed injectively in
`ℝ²` and its undirected edges (`u < v`) are represented by continuous injective arcs
`[0, 1] → ℝ²` meeting vertices only at their endpoints and otherwise pairwise disjoint. -/
def IsPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (vpos : Fin n → ℝ × ℝ) (ecurve : Fin n → Fin n → ℝ → ℝ × ℝ),
    Function.Injective vpos ∧
    (∀ u v : Fin n, u < v → G.Adj u v →
      ContinuousOn (ecurve u v) (Set.Icc 0 1) ∧
      Set.InjOn (ecurve u v) (Set.Icc 0 1) ∧
      ecurve u v 0 = vpos u ∧
      ecurve u v 1 = vpos v ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w : Fin n, ecurve u v t ≠ vpos w) ∧
    (∀ u₁ v₁ u₂ v₂ : Fin n, u₁ < v₁ → u₂ < v₂ →
      G.Adj u₁ v₁ → G.Adj u₂ v₂ → (u₁, v₁) ≠ (u₂, v₂) →
      ∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1,
        ecurve u₁ v₁ t₁ ≠ ecurve u₂ v₂ t₂)

/-- A tree decomposition of a finite simple graph `G` over a nonempty finite tree `T`. -/
structure TreeDecomp {n : ℕ} (G : SimpleGraph (Fin n)) where
  /-- Number of nodes in the decomposition tree. -/
  m : ℕ
  /-- The decomposition tree is nonempty. -/
  hm : 0 < m
  /-- Underlying tree graph on `Fin m`. -/
  T : SimpleGraph (Fin m)
  /-- `T` is a tree (connected and acyclic). -/
  hTree : T.IsTree
  /-- Bag assigned to each node of `T`. -/
  bag : Fin m → Finset (Fin n)
  /-- Every vertex appears in at least one bag. -/
  cover : ∀ v : Fin n, ∃ t : Fin m, v ∈ bag t
  /-- Every edge has both endpoints together in at least one bag. -/
  edge_cover : ∀ u v : Fin n, G.Adj u v → ∃ t : Fin m, u ∈ bag t ∧ v ∈ bag t
  /-- For every vertex, the nodes whose bags contain it induce a connected subtree of `T`. -/
  connected : ∀ v : Fin n, (T.induce {t : Fin m | v ∈ bag t}).Connected

/-- Exact treewidth of `G`: minimum over all tree decompositions of `max_t |bag t| - 1`
(yielding `-1` for the empty graph `n = 0`). -/
noncomputable def tw {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ :=
  ((sInf {k : ℕ | ∃ D : TreeDecomp G, ∀ t : Fin D.m, (D.bag t).card ≤ k} : ℕ) : ℤ) - 1

/-- Encoding of `G`: `1^n 0` followed by the `n(n-1)/2` upper-triangular adjacency bits in
lexicographic order of pairs `(i, j)` with `i < j`. -/
noncomputable def encGraph {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool :=
  letI := Classical.decRel G.Adj
  List.replicate n true ++ [false] ++
    (List.finRange n).flatMap (fun i =>
      ((List.finRange n).filter (fun j => i < j)).map (fun j => decide (G.Adj i j)))

/-- Signed binary encoding `bin_±(z)`: sign bit `false` (`≥ 0`) or `true` (`< 0`),
followed by MSB-first binary digits of `|z|` (`[false]` for `0`, no leading zeros
otherwise). -/
def binPM (z : ℤ) : List Bool :=
  decide (z < 0) :: if z.natAbs = 0 then [false] else (Nat.bits z.natAbs).reverse

/-- Deterministic polynomial-time computability on binary strings via a finite-alphabet TM2
machine halting within a fixed polynomial bound on every input string. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Is there a uniform deterministic polynomial-time algorithm computing the exact treewidth
`tw(G)` of every finite simple planar graph `G`? (A proof of either this statement or its
negation resolves the problem.) -/
theorem main :
    ∃ f : List Bool → List Bool,
      PolyTime f ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        IsPlanar G →
        f (encGraph G) = binPM (tw G) := by
  sorry

end OMA.S_b2_tcs_0771
