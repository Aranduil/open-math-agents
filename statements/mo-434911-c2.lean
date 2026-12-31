-- corrects: mo-434911
import Mathlib

/-!
# Closed form for `a(2^m (2^n - 2^p - 1))` for the sequence A329369 (corrected edition)

Source: https://mathoverflow.net/questions/434911
Credit: @yhay81

Correction of `mo-434911` (originally submitted by @Genbox): the original statement only checked
the known Ehrenborg-Steingrimsson formula for `a(2^m (2^n - 1))` on the finite range
`0 ≤ m ≤ 4`, `0 ≤ n ≤ 4`, leaving both the general formula and the question's conjectured closed
form for `a(2^m (2^n - 2^p - 1))` unstated. This corrected edition states the exact closed form
asked for in the question for all `n > 2`, `m ≥ 0`, and `0 < p < n - 1`:

`a(2^m (2^n - 2^p - 1)) = ∑_{i=1}^n i! i^m (-1)^{n-i} ((i - p + 1) S(n, i) - S(n - p, i - p) + ∑_{j=0}^{p-2} ((p - j - 1) / j!) S(n - p, i - j) ∑_{k=0}^j (i - k)^p C(j, k) (-1)^k)`.

Conventions:
* `q` and `a` are any functions `ℕ → ℕ` satisfying the defining equations from the question
  (`q (2n + 1) = 0`, `q (2n) = q n + 1` for `n ≥ 1`, `a 0 = 1`, `a (2n + 1) = a n`, and
  `a (2n) = a n + a (n - 2^(q n)) + a (2n - 2^(q n))` for `n ≥ 1`), as in `mo-434911`.
* `stirlingInt n k` is `Nat.stirlingSecond n k.toNat` for `k ≥ 0` and `0` for `k < 0`, matching
  the question's convention `S(n, k) = 0` for `n ≥ 0, k < 0`.
* The identity is stated in `ℚ` so that the factor `(p - j - 1) / j!` appears verbatim.
-/

namespace OMA.S_mo_434911_c2

/-- Stirling number of the second kind extended by `0` on negative second arguments. -/
def stirlingInt (n : ℕ) (k : ℤ) : ℤ :=
  if k < 0 then 0 else (Nat.stirlingSecond n k.toNat : ℤ)

theorem main : ∀ q a : ℕ → ℕ,
    (∀ n, q (2 * n + 1) = 0) → (∀ n, 1 ≤ n → q (2 * n) = q n + 1) →
    a 0 = 1 → (∀ n, a (2 * n + 1) = a n) →
    (∀ n, 1 ≤ n → a (2 * n) = a n + a (n - 2 ^ q n) + a (2 * n - 2 ^ q n)) →
    ∀ n m p : ℕ, 2 < n → 0 < p → p < n - 1 →
      (a (2 ^ m * (2 ^ n - 2 ^ p - 1)) : ℚ) =
        ∑ i ∈ Finset.Icc 1 n,
          (i.factorial : ℚ) * (i : ℚ) ^ m * (-1 : ℚ) ^ (n - i) *
            (((i : ℚ) - (p : ℚ) + 1) * (stirlingInt n (i : ℤ) : ℚ) -
              (stirlingInt (n - p) ((i : ℤ) - (p : ℤ)) : ℚ) +
              ∑ j ∈ Finset.range (p - 1),
                (((p : ℚ) - (j : ℚ) - 1) / (j.factorial : ℚ)) *
                  (stirlingInt (n - p) ((i : ℤ) - (j : ℤ)) : ℚ) *
                  ∑ k ∈ Finset.range (j + 1),
                    ((i : ℚ) - (k : ℚ)) ^ p * (j.choose k : ℚ) * (-1 : ℚ) ^ k) := by
  sorry

end OMA.S_mo_434911_c2
