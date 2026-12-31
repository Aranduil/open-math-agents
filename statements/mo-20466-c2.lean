-- corrects: mo-20466
import Mathlib

/-!
# continuous selection of a multivalued function?

Source: https://mathoverflow.net/questions/20466
Credit: corrected version by @pankajarm (former edition by @connoranderson).

The question. Let S be a compact subset of R^n and let A be a k x n matrix with k < n, viewed
as a linear map from R^n to R^k. Let T = A(S). Is there a continuous function g from T to S
with A g(y) = y for all y in T?

What is stated. The answer is no: `main` is the negation of the claim that such a g exists
for all n, k, S and A as in the question. Here R^n is `Fin n → ℝ`, the map is `A.mulVec`,
T is the image `A.mulVec '' S` with the subspace topology, and g is a continuous map between
the subtypes of T and S.

What changed. The former edition did not state the posed question. It stated a variant chosen
by its author: a compact convex set with no continuous section for a projection from R^3 to
R^2, together with a positive result for convex sets and maps to R. The site's review flagged
it for that. This edition states the question as posed, for arbitrary compact sets, and
settles it.

Earlier work. The negative answer is in the asker's own comment at the source, with the
example n = 2, k = 1, S the union of the segments [-1,0] x {1} and [0,1] x {0}, and A the
first coordinate; then T = [-1,1] and there is a problem at y = 0. The proof file uses this
example. A second comment at the source notes that what is lacking is convexity.
-/

namespace OMA.S_mo_20466_c2

theorem main :
    ¬ ∀ (n k : ℕ), k < n → ∀ (S : Set (Fin n → ℝ)), IsCompact S →
      ∀ A : Matrix (Fin k) (Fin n) ℝ,
        ∃ g : (A.mulVec '' S) → S, Continuous g ∧ ∀ y, A.mulVec (g y : Fin n → ℝ) = y := by
  sorry

end OMA.S_mo_20466_c2
