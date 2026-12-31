-- corrects: mo-138287
import Mathlib

/-!
# Maximum weighted vertex sequence subject to neighbour inclusion

Source: https://mathoverflow.net/questions/138287 (question and comments)
Formalization: corrected edition of mo-138287 (originally AI-generated with Codex,
submitted by @Genbox).
Credit: @yhay81

Given a finite simple undirected graph `G = (V, E)` with real vertex weights `w : V → ℝ` and
an integer `k ≥ 1`, a vertex sequence `s = (v_1, ..., v_k)` is valid if every repeated
occurrence of a vertex `v` is preceded (since the previous occurrence of `v`) by at least one
neighbour of `v` in `G`. The question asks for the tightest possible upper bound on the
maximum average weight `(1 / k) * ∑_{i=1}^k w(v_i)` over valid length-`k` sequences.

The parent statement `mo-138287` formalized only the three-step sequence on the two-vertex
edge `K_2`. This corrected edition formalizes (using `SimpleGraph V` and `List V`):
1. The exact characterization of realizable vertex-count vectors `c : V → ℕ`: there exists a
   valid sequence `s` with `s.count v = c v` for all `v` if and only if
   `∀ v, c v ≤ 1 + ∑ u ∈ G.neighborFinset v, c u`.
2. The exact tightest upper bound on the average weight for all finite simple graphs `G`,
   weights `w : V → ℝ`, and `k > 0`: a real number `M` upper-bounds `(s.map w).sum / k` over
   all valid length-`k` sequences iff it upper-bounds `(∑ v, c v * w v) / k` over all feasible
   count vectors `c` summing to `k`; moreover, whenever a feasible count vector of sum `k`
   exists, the maximum average weight is attained by a valid length-`k` sequence.
3. The LP weak-duality upper bound: if `y ≥ 0` and `w v + ∑_{u ∈ N(v)} y u ≤ λ + y v` for
   all `v`, then every valid length-`k` sequence has average weight at most `λ + (∑ y v) / k`.
4. The exact closed-form maximum total weight on `K_2` (`⊤ : SimpleGraph Bool`) for all
   `k > 0` (`⌈k/2⌉ * max a b + ⌊k/2⌋ * min a b`, attained), together with the parent `k = 3`
   inequality.

Not covered: polynomial-time algorithms to optimize the resulting integer program (or checking
when its LP relaxation is tight / integral for general graphs).
-/

namespace OMA.S_mo_138287_c2

/-- Vertex weight function on the two-vertex graph `Bool`, preserved from `mo-138287`. -/
def weight (a b : ℝ) (v : Bool) : ℝ := if v then a else b

/-- A sequence of vertices satisfies the neighbour-inclusion rule iff between any two
occurrences of the same vertex there is at least one neighbour of that vertex. -/
def ValidSeq {V : Type} (G : SimpleGraph V) (s : List V) : Prop :=
  ∀ (i j : ℕ) (hi : i < s.length) (hj : j < s.length),
    i < j → s[i] = s[j] →
      ∃ (t : ℕ) (ht : t < s.length), i < t ∧ t < j ∧ G.Adj s[i] s[t]

/-- Feasibility condition on vertex-count vectors `c : V → ℕ`. -/
def IsFeasibleCount {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → ℕ) : Prop :=
  ∀ v : V, c v ≤ 1 + ∑ u ∈ G.neighborFinset v, c u

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c : V → ℕ),
      (∃ s : List V, ValidSeq G s ∧ ∀ v : V, s.count v = c v) ↔ IsFeasibleCount G c) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (w : V → ℝ) (k : ℕ), 0 < k →
      (∀ M : ℝ,
        (∀ s : List V, ValidSeq G s → s.length = k → (s.map w).sum / (k : ℝ) ≤ M) ↔
        (∀ c : V → ℕ, (∑ v : V, c v) = k → IsFeasibleCount G c →
          (∑ v : V, (c v : ℝ) * w v) / (k : ℝ) ≤ M)) ∧
      ((∃ c : V → ℕ, (∑ v : V, c v) = k ∧ IsFeasibleCount G c) →
        ∃ s : List V, ValidSeq G s ∧ s.length = k ∧
          ∀ t : List V, ValidSeq G t → t.length = k →
            (t.map w).sum / (k : ℝ) ≤ (s.map w).sum / (k : ℝ))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (w y : V → ℝ) (lam : ℝ) (k : ℕ), 0 < k →
      (∀ v : V, 0 ≤ y v) →
      (∀ v : V, w v + ∑ u ∈ G.neighborFinset v, y u ≤ lam + y v) →
      ∀ s : List V, ValidSeq G s → s.length = k →
        (s.map w).sum / (k : ℝ) ≤ lam + (∑ v : V, y v) / (k : ℝ)) ∧
    (∀ (a b : ℝ) (k : ℕ), 0 < k →
      (∀ s : List Bool, ValidSeq (⊤ : SimpleGraph Bool) s → s.length = k →
        (s.map (weight a b)).sum ≤ (((k + 1) / 2 : ℕ) : ℝ) * max a b + ((k / 2 : ℕ) : ℝ) * min a b) ∧
      (∃ s : List Bool, ValidSeq (⊤ : SimpleGraph Bool) s ∧ s.length = k ∧
        (s.map (weight a b)).sum = (((k + 1) / 2 : ℕ) : ℝ) * max a b + ((k / 2 : ℕ) : ℝ) * min a b)) ∧
    (∀ (a b : ℝ) (u v w : Bool), u ≠ v → v ≠ w →
      weight a b u + weight a b v + weight a b w ≤ max (2 * a + b) (a + 2 * b)) := by
  sorry

end OMA.S_mo_138287_c2
