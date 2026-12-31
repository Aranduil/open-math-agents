-- corrects: oeis-a027088
import Mathlib

/-!
# A027088: corrected sign in Mathar's D-finite recurrence for A027082(n, 2n-1)

Source: https://oeis.org/A027088 (and https://oeis.org/A027082)
Parent formalization: `statements/oeis-a027088.lean` (Credit: @vivanpoddar).
Credit: @yhay81

The sequence (offset 1) begins 1, 3, 6, 16, 41, 107, 283, 757, 2043, 5557, ...
It is defined as in the name of the entry, a(n) = T(n, 2n-1), where T is the irregular triangular
array of A027082: T(n,0) = 1 for n >= 1; T(n,1) = T(n,2) = 1 for n >= 1;
T(n,k) = T(n-1,k-3) + T(n-1,k-2) + T(n-1,k-1) for 3 <= k <= 2n-1 and n >= 2; and
T(n,2n) = T(n-1,2n-3) + T(n-1,2n-2) for n >= 2 (row 0 is the single entry 1).

The parent edition `oeis-a027088` (flagged on 2026-11-28, PR #27673) transcribed R. J. Mathar's
printed leading coefficient `+3*(n+1)*(18*n-85)` verbatim, which fails at `n = 7` due to a single
printed sign typo; the remaining six coefficient polynomials match the unique order-6, degree-2
recurrence satisfied by `a(n) = T(n, 2n-1)`.

This corrected edition keeps `T` and `a` verbatim from `oeis-a027088` and states the sign-corrected
D-finite recurrence for all `n >= 7`:
`-3*(n+1)*(18*n-85)*a(n) + (292*n^2-1316*n-255)*a(n-1) + (-218*n^2+1213*n-1056)*a(n-2)
+ 2*(-248*n^2+1666*n-2223)*a(n-3) + (-50*n^2-497*n+3243)*a(n-4) + (-52*n^2+80*n+765)*a(n-5)
+ 3*(22*n-83)*(n-6)*a(n-6) = 0`.
-/

namespace OMA.S_oeis_a027088_c2

/-- The irregular triangular array of A027082 (0 outside row n, which has entries k = 0..2n). -/
def T : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | (n + 1), k =>
    if k ≤ 2 then 1
    else if k ≤ 2 * n + 1 then T n (k - 3) + T n (k - 2) + T n (k - 1)
    else if k = 2 * n + 2 then T n (2 * n - 1) + T n (2 * n)
    else 0

/-- A027088: a(n) = T(n, 2n-1). -/
def a (n : ℕ) : ℕ := T n (2 * n - 1)

/-- The sign-corrected D-finite recurrence for A027088 for all `n >= 7`. -/
theorem main : ∀ n : ℕ, 7 ≤ n →
    -3 * ((n : ℤ) + 1) * (18 * n - 85) * a n + (292 * (n : ℤ) ^ 2 - 1316 * n - 255) * a (n - 1)
      + (-218 * (n : ℤ) ^ 2 + 1213 * n - 1056) * a (n - 2)
      + 2 * (-248 * (n : ℤ) ^ 2 + 1666 * n - 2223) * a (n - 3)
      + (-50 * (n : ℤ) ^ 2 - 497 * n + 3243) * a (n - 4)
      + (-52 * (n : ℤ) ^ 2 + 80 * n + 765) * a (n - 5)
      + 3 * (22 * (n : ℤ) - 83) * ((n : ℤ) - 6) * a (n - 6) = 0 := by
  sorry

end OMA.S_oeis_a027088_c2
