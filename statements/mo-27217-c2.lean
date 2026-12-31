-- corrects: mo-27217
import Mathlib

/-!
# Multidigraphs with the degree profile of a symmetric binary operation (loopless)

Source: https://mathoverflow.net/questions/27217
Credit: @yhay81 (correcting `mo-27217`, originally submitted by @marcusbuffett).

Question (MathOverflow 27217): a symmetric function `f : X × X → X` on a set of `n` elements gives
a multidigraph with `n` object nodes and `n(n+1)/2` argument nodes: each object node has `n + 1`
out-arrows, and each argument node has exactly 2 in-arrows and 1 out-arrow. Conversely, take any
loopless multidigraph on `N = n(n+3)/2` nodes with property P (`n` object nodes with `n + 1`
out-arrows each, and `n(n+1)/2` argument nodes with 2 in-arrows and 1 out-arrow each). The asker
asks whether such a multidigraph can be shown to be bipartite between object and argument nodes.

What changed relative to `mo-27217`:
- Adds the looplessness hypothesis `∀ v, E v v = 0`, excluding the degenerate `n = 1`
  self-loop counterexample flagged in open review (with no loops, the `n = 1` case is bipartite).
- Preserves the exact node count `n * (n + 3) / 2`, object set `O` of size `n`, out-degree
  `n + 1` on `O`, in-degree `2` and out-degree `1` outside `O`, and bipartiteness conclusion.

Conventions:
- A loopless multidigraph on `Fin N` is `E : Fin N → Fin N → ℕ` with `∀ v, E v v = 0`, where
  `E u v` counts arrows from `u` to `v`.
- Out-arrows of `v` are `∑ w, E v w` and in-arrows of `v` are `∑ u, E u v`.

Not covered: the `n = 1` self-loop example (excluded) and stronger conditions beyond
looplessness (such as constraining in-degrees of object nodes).
-/

namespace OMA.S_mo_27217_c2

/-- Every loopless multidigraph with property P is bipartite between object and argument nodes. -/
theorem main : ∀ (n : ℕ) (E : Fin (n * (n + 3) / 2) → Fin (n * (n + 3) / 2) → ℕ)
    (O : Finset (Fin (n * (n + 3) / 2))), O.card = n →
    (∀ v, E v v = 0) →
    (∀ v ∈ O, ∑ w, E v w = n + 1) →
    (∀ v ∉ O, ∑ u, E u v = 2 ∧ ∑ w, E v w = 1) →
    ∀ u v, 0 < E u v → (u ∈ O ↔ v ∉ O) := by
  sorry

end OMA.S_mo_27217_c2
