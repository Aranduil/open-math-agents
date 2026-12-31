-- corrects: mo-277808
import Mathlib

/-!
# Special vertices in chordal graphs: exact threshold `k ≥ 3`

Source: https://mathoverflow.net/questions/277808
Corrects: mo-277808
Credit: @yhay81 (original statement `mo-277808` by @marcusbuffett).

Let `G` be an `n`-vertex chordal graph (admitting a perfect elimination ordering). The question
asks whether, for a given natural number `k`, there exists `ε > 0` such that every `n`-vertex
chordal graph has at least `ε * n` vertices `v` satisfying `deg(v) ≤ k * ω(G[N(v)])`.

What changed from `mo-277808`.
The parent statement claimed this holds for all `k : ℕ`, which was refuted by the small case
`k = 1` (path graphs). The open-review flag noted that `k = 1` is degenerate and suggested
starting at `k ≥ 2`. In fact, the threshold is sharp at `k = 3`:
- For `k = 2`, the statement is still false (take the `r`-th power of a path of length `r * T`,
  with one simplicial vertex attached to each consecutive disjoint `r`-clique; every interior
  path vertex has degree `2r + 1` and neighborhood clique number `r`, leaving at most
  `T + 2r` good vertices out of `(r + 1) * T`). Consequently it fails for all `k ≤ 2`.
- For every `k ≥ 3`, the statement is true with `ε = (k - 2) / (k - 1) > 0`.

This corrected edition preserves `Chordal` and `goodCount` verbatim from `mo-277808` and states
the complete characterization for all `k : ℕ` (`↔ 3 ≤ k`).
-/

namespace OMA.S_mo_277808_c2

/-- A perfect elimination ordering witnesses that the graph is chordal. -/
def Chordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i j k, i < j → i < k → j ≠ k →
    G.Adj (e i) (e j) → G.Adj (e i) (e k) → G.Adj (e j) (e k)

noncomputable def goodCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun v =>
    (G.neighborSet v).ncard ≤ k * (G.induce (G.neighborSet v)).cliqueNum).card

/-- A chordal graph is guaranteed a positive linear fraction of vertices with
`deg(v) ≤ k * ω(G[N(v)])` if and only if `k ≥ 3`. -/
theorem main :
    ∀ k : ℕ,
      (∃ ε : ℝ, 0 < ε ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Chordal G →
          ε * (n : ℝ) ≤ (goodCount G k : ℝ)) ↔ 3 ≤ k := by
  sorry

end OMA.S_mo_277808_c2
