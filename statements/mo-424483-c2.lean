-- corrects: mo-424483
import Mathlib

/-!
# Möbius-inversion identity and limiting density for counting coprime pairs `(i, ⌊n/i⌋)` (corrected edition)

Source: https://mathoverflow.net/questions/424483
Credit: @yhay81

Correction of `mo-424483` (originally submitted by @Genbox): the original statement checked the
Möbius-inversion decomposition derived in the question only for the finite range `1 ≤ j ≤ n ≤ 40`
and omitted the asymptotic limit `f(n) / n → c` featured in the question's title.

This corrected edition formalizes both:
1. The exact Möbius-inversion decomposition for all `n, j : ℕ` with `1 ≤ j ≤ n`, keeping the
   exact definition of `f` and the exact formula from `mo-424483`.
2. The exact limiting density asked about in the title:
   `f(n) / n → ∑_{k=1}^∞ φ(k) / (k^2 (k + 1))` as `n → ∞` (written over `x : ℕ` with `k = x + 1`).

Conventions:
* `f n = #{i ∈ [1, n] | gcd i (n / i) = 1}`.
* `ArithmeticFunction.moebius` is Mathlib's Möbius function; `Nat.totient` is Euler's totient.
* Not stated: a closed-form evaluation of the constant `∑_{k=1}^∞ φ(k) / (k^2 (k + 1))`
  (approximately `0.7883854354...`).
-/

namespace OMA.S_mo_424483_c2

/-- `f n` = number of `i ∈ [1, n]` with `gcd i ⌊n/i⌋ = 1`. -/
def f (n : ℕ) : ℕ := ((Finset.Icc 1 n).filter fun i => Nat.gcd i (n / i) = 1).card

theorem main :
    (∀ n j : ℕ, 1 ≤ j → j ≤ n →
      (f n : ℤ) =
        (((Finset.Icc 1 (n / (j + 1))).filter fun i => Nat.gcd i (n / i) = 1).card : ℤ) +
        ∑ d ∈ Finset.Icc 1 j, ArithmeticFunction.moebius d *
          ∑ x ∈ Finset.Icc 1 (j / d),
            ((n / (x * d * d) : ℕ) - (n / ((x * d + 1) * d) : ℕ) : ℤ)) ∧
    Filter.Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) Filter.atTop
      (nhds (∑' x : ℕ, (Nat.totient (x + 1) : ℝ) / (((x + 1 : ℕ) : ℝ) ^ 2 * ((x + 2 : ℕ) : ℝ)))) := by
  sorry

end OMA.S_mo_424483_c2
