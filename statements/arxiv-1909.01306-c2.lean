-- corrects: arxiv-1909.01306
import Mathlib

/-!
# The conjectural inequality 0.5 < V(a,n)/n < 0.75 for visible points in lattice parallelograms

Source: Gabriel Khan, Mizan R. Khan, Joydip Saha and Peng Zhao, *A conjectural inequality for
visible points in lattice parallelograms*, https://arxiv.org/abs/1909.01306 (2019), abstract and
Section 5.
Credit: @pankajarm

What the source asks. The problem text says: "Prove or disprove: for all integers
$1<a<n-1$ with $\gcd(a,n)=1$, $$0.5<\frac{V(a,n)}{n}<0.75 .$$" There
`P_{a,n} = {t₁(1,0) + t₂(a,n) : 0 ≤ t₁, t₂ ≤ 1}`, a lattice point `(x, y)` is visible when
`gcd(x, y) = 1`, and `V(a, n)` is the number of visible lattice points in the interior of
`P_{a,n}`. The paper's own wording (abstract and Section 5) is: "The numerics and graphs suggest
the conjecture that for a ≠ 1, n-1, V(a,n)/n satisfies the inequality 0.5 < V(a,n)/n < 0.75",
with `1 ≤ a < n` and `gcd(a, n) = 1`.

What is stated here: that conjecture, for every `n` and every `a` with `2 ≤ a ≤ n - 2` and
`gcd(a, n) = 1`. Both bounds are strict.

What was wrong with the former edition. The merged statement of this problem (statement by
marcusbuffett, upstream pull request 52404; proofs in pull requests 53231 and 156801) states only
the paper's Theorem 2 (`V(a,n) = n - 1` iff `a = 1`, `V(a,n) = 1` iff `a = n - 1`) and
Proposition 3 (`V(a,n) = V(b,n)` for `ab ≡ 1 (mod n)`), which the paper proves itself, and leaves
the conjecture out; the site flagged it on 2026-11-30 for that reason ("formalizes the paper's
easy facts ..., not the conjecture"), see also review issue 114768.

Earlier work. No proof of the inequality was found: not in the upstream issues and pull requests
on this id, not in google-deepmind/formal-papers-2019, not by a GitHub code search for the arXiv
number; Semantic Scholar lists no paper citing the source. The same authors' later paper
(G. Khan, M. R. Khan, R. R. Khan and P. Zhao, *A geometric relationship between continued
fractions and clean lattice parallelograms*, INTEGERS 26 (2026) #A10,
doi 10.5281/zenodo.18154142) describes the interior hull of `P_{a,n}`; its acknowledgements say
that continued fractions were never made to work for counting the visible points, and it
neither proves nor cites the inequality. google-deepmind/formal-papers has lattice counts in
boxes for the modular hyperbola `x y ≡ c (mod q)`
(PaperLib/NumberTheory/Farey/ModularHyperbola.lean), a different count, not used here.

Formalization notes:
* The definitions `interiorPoints` and `V` are those of the merged statement, word for word.
* `a ≠ 1, n - 1` with `1 ≤ a < n` is written `2 ≤ a` and `a + 2 ≤ n`.
* `0.5 < V/n < 0.75` is stated without division as `n < 2 V` and `4 V < 3 n`.
* Both bounds are sharp in the limit: `V(2, n)/n` tends to `3/4` and `V((n-1)/2, n)/n` to `1/2`.
-/

namespace OMA.S_arxiv_1909_01306_c2

/-- The lattice points in the interior of `P_{a,n}`: the points `t₁ (1, 0) + t₂ (a, n)` of `ℤ²`
with `0 < t₁ < 1` and `0 < t₂ < 1`. -/
def interiorPoints (a n : ℕ) : Set (ℤ × ℤ) :=
  {p | ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < 1 ∧ 0 < t₂ ∧ t₂ < 1 ∧
    (p.1 : ℝ) = t₁ * 1 + t₂ * a ∧ (p.2 : ℝ) = t₁ * 0 + t₂ * n}

/-- `V(a, n)`: the number of visible lattice points in the interior of `P_{a,n}`. -/
noncomputable def V (a n : ℕ) : ℕ :=
  {p : ℤ × ℤ | p ∈ interiorPoints a n ∧ Int.gcd p.1 p.2 = 1}.ncard

theorem main : ∀ a n : ℕ, 2 ≤ a → a + 2 ≤ n → Nat.Coprime a n →
    n < 2 * V a n ∧ 4 * V a n < 3 * n := by
  sorry

end OMA.S_arxiv_1909_01306_c2
