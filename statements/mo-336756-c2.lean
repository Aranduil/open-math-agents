-- corrects: mo-336756
import Mathlib

/-!
# The growth of the largest coefficient for the reflection group D_n

Source: https://mathoverflow.net/questions/336756

Credit: @pankajarm

Let M(n) be the largest coefficient of the Poincare polynomial (growth series) of the reflection
group D_n, the rows of OEIS A162206: 1, 2, 6, 30, 212, 1924, 21280, ... The question observes that
the ratios M(n+1)/M(n) are 3, 5, 7.07, 9.08, 11.06, ... and asks how to prove that they are about
2n-1 for large n.

The merged statement mo-336756 only listed M(1), ..., M(6).

Definitions. The Poincare polynomial of a finite Coxeter group W is the sum of q^(length of w) over
w in W. For D_n it is the product of (1 - q^d)/(1 - q) = 1 + q + ... + q^(d-1) over the degrees
d = 2, 4, ..., 2n-2 and n; this formula is the one given with the question, and it is the definition
of `poincare` below. `M n` is the largest of its coefficients.

What is stated. M(n+1)/M(n) - (2n-1) tends to 0. This is the sharp reading of the question: the
constant -1 is identified, while M(n+1)/M(n) ~ 2n would not see it. M(n) is at least 1 for n >= 1
(the coefficient of q^0 is 1), so the quotient is the true one.

Earlier work. The result was already proved on paper: PythonProgrammer77 (with Codex) posted a
written proof in a comment on upstream issue 133175 (27 December 2026; commit 96748500191f of their
copy of the repository, research/mo-336756/README.md) of the sharper expansion
M(n+1)/M(n) = 2n - 1 + 27/(50n) - 359199/(245000 n^2) + O(n^(-3)), by Fourier inversion at the
central coefficient. Their Lean file covers the unimodality step, two power sums and the arithmetic
of the constants, and not the limit. What is claimed here is only the Lean proof of the limit.
geoffreybyers (issue 133175) and jswiergo (issue 122068) pointed out that the merged statement does
not answer the question.
-/

namespace OMA.S_mo_336756_c2

open Polynomial Finset Filter Topology

/-- The Poincare polynomial of `D_n`: the product of `1 + q + ... + q^(d-1)` over the degrees
`d = 2, 4, ..., 2 (n - 1)` and `d = n`. -/
noncomputable def poincare (n : ℕ) : ℕ[X] :=
  (∏ i ∈ Icc 1 (n - 1), ∑ j ∈ range (2 * i), X ^ j) * ∑ j ∈ range n, X ^ j

/-- The largest coefficient of the Poincare polynomial of `D_n`. -/
noncomputable def M (n : ℕ) : ℕ := (poincare n).support.sup (poincare n).coeff

theorem main :
    Tendsto (fun n : ℕ => (M (n + 1) : ℝ) / M n - (2 * n - 1)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_336756_c2
