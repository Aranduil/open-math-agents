-- corrects: arxiv-1805.06848
import Mathlib

/-!
# The edge-statistics conjecture

Source: https://arxiv.org/abs/1805.06848
Credit: corrected version by @pankajarm (former edition by @ember-lab-admin).

The former edition required the bound for every graph order n. Its disproof
takes n = k and a graph with just one edge. The sole k-set then has one edge.
This leaves open the bound for large n in Conjecture 1.1.

Stated here: For each real ε > 0 there is a natural number K such that for
each natural k ≥ K there is a threshold N. For all natural n ≥ N, all natural
ℓ strictly between 0 and C(k,2), and every simple graph on Fin n, at most
(1/e + ε) C(n,k) of its k-element vertex sets induce exactly ℓ edges.
The count uses unordered pairs once each, with the lesser vertex first.
The constant e is Real.exp 1. The threshold works simultaneously for all
ℓ and all graphs. The proof takes N = Rk for R large in terms of ε and
uses averaging over Rk-element subsets to cover larger graph orders.

Not stated here: The question asks for the upper bound. The sharpness examples
and the separate conjecture about copies of a specified graph are outside
that claim.

Earlier work. Noga Alon, Dan Hefetz, Michael Krivelevich and Mykhaylo Tyomkyn,
Edge-statistics on large graphs (arXiv:1805.06848, 2018), Conjecture 1.1,
formulated the bound for the limiting maximum fraction as n tends to infinity.
Their introduction gives the random graph example for ℓ = 1 and the complete
bipartite example for ℓ = k − 1. Their addendum records the resolution.
Matthew Kwan, Benny Sudakov and Tuan Tran, Anticoncentration for subgraph
statistics (arXiv:1807.05202, 2019), Theorem 1.1, settle the regime where
both ℓ and C(k,2) − ℓ grow faster than k. Jacob Fox and Lisa Sauermann,
A completion of the proof of the edge-statistics conjecture (arXiv:1809.01352,
2020), Theorem 1.2, handle ℓ ≤ Ck for each fixed C. Independently Anders
Martinsson, Frank Mousset, Andreas Noever and Miloš Trujić, The edge-statistics
conjecture for ℓ ≪ k^(6/5) (arXiv:1809.02576, 2019), Theorem 1.4, handle
positive ℓ = o(k^(6/5)). Complementation covers the other end of the range.
Vishesh Jain, Matthew Kwan, Dhruv Mubayi and Tuan Tran, The edge-statistics
conjecture for hypergraphs (arXiv:2505.03954, 2025), Theorem 1.1, give a
unified proof for each fixed uniformity. The graph case is uniformity two.

@jarrettbranch supplied the former statement in PR #82992 and @ember-lab-admin
the disproof in PR #88498, both on 29 November 2026. Shorter versions of that
counterexample were proposed by @jacksundaynature (#191309, 4 December 2026),
@scsa007316 (#224412, 7 December 2026), @gabriellignelli (#241712, 9 December
2026) and @markbentzjr (#305822, 17 December 2026). @jswiergo identified
the missing large-order hypothesis in issue #137150 on 30 November 2026.
@hermitokatt confirmed the limiting interpretation on 1 December 2026 and
@eltociear on 25 December 2026.

The mathematical result is published. Only this Lean statement and its Lean
proof are claimed here.
-/

namespace OMA.S_arxiv_1805_06848_c2

/-- The number of edges of `G` induced on `S`. -/
def inducedEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card

/-- The edge-statistics conjecture. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ ℓ : ℕ, 0 < ℓ → ℓ < k.choose 2 →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ((((Finset.univ : Finset (Fin n)).powersetCard k).filter fun S => inducedEdges G S = ℓ).card
      : ℝ) ≤ (1 / Real.exp 1 + ε) * n.choose k := by
  sorry

end OMA.S_arxiv_1805_06848_c2
