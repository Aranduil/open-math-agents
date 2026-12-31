-- corrects: mo-442285
import Mathlib

/-!
# Hankel determinants of Catalan convolutions

Source: Johann Cigler, https://mathoverflow.net/questions/442285 (CC BY-SA 4.0).
Credit: @connoranderson (parent statement mo-442285).

MathOverflow 442285 asks how to prove (at least for q = 1) that for every integer k >= 1,
every n >= 0 and every m in {0, 1, ..., k}, the Hankel determinant of size k * n formed
from the shifted coefficients of (c(x) - 1)^k (where c(x) is the Catalan generating
function) equals (-1)^(C(k,2) * n) * (n + 1)^m.

The parent statement mo-442285 conjoined this main q = 1 identity with two additional
remarks copied with printed typos: the Narayana q-version (printed with [n+1]_q instead
of [n+1]_{q^k}) and the neighboring-size Bernoulli leading coefficient (off by a factor
of 2). This corrected edition isolates and states Cigler's exact main q = 1 conjecture
verbatim using the parent definitions `catalanConvolution` and `hankel`.

Not covered: the Narayana q-analog remark (with the corrected factor [n+1]_{q^k}, proved
for m <= 2 by Guo-Niu Han in arXiv:2512.12603) and the neighboring-size polynomial
degree/leading-coefficient remark.
-/

namespace OMA.S_mo_442285_c2

/-- The coefficient of x^t in (c(x) - 1)^k. For positive k and t, the displayed
ballot number is (k/t) binom(2t, t - k) when t >= k, and zero otherwise. -/
def catalanConvolution (k t : ℕ) : ℚ :=
  if k = 0 then (if t = 0 then 1 else 0) else
  if t = 0 then 0 else
    (((2 * t - 1).choose (t + k - 1) : ℕ) : ℚ) - (((2 * t - 1).choose (t + k) : ℕ) : ℚ)

/-- The size-zero determinant is 1 by the empty determinant convention. -/
noncomputable def hankel (c : ℕ → ℚ) (N m : ℕ) : ℚ :=
  (Matrix.of fun i j : Fin N => c (i.val + j.val + m + 1)).det

/-- Cigler's q = 1 Hankel determinant identity for all k >= 1, n >= 0, and 0 <= m <= k. -/
theorem main : ∀ k : ℕ, 0 < k →
    ∀ n m : ℕ, m ≤ k →
      hankel (catalanConvolution k) (k * n) m =
        (-1 : ℚ) ^ (k.choose 2 * n) * (n + 1 : ℕ) ^ m := by
  sorry

end OMA.S_mo_442285_c2
