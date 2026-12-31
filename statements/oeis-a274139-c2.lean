-- corrects: oeis-a274139
import Mathlib

/-!
# A274139: a(n) = 2*A082392(n-1)^2

Source: https://oeis.org/A274139 and https://oeis.org/A082392 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition by
@ivillar.

A274139 (offset 1): "a(n) = 2^A000265(n) = 2^numerator(n/2^n), a sequence related to Oresme
numbers." Data: 2, 2, 8, 2, 32, 8, 128, 2, 512, 32, ...
A082392 (offset 0): "Expansion of (1/x) * Sum_{k>=0} x^2^k / (1 - 2*x^2^(k+1))." Data: 1, 1, 2,
1, 4, 2, 8, 1, 16, 4, ...
Formula section of A274139: "a(n) = 2*A082392(n)^2 (conjecture)."

Formalization notes.
* A000265(n) is the odd part of n, written `n / 2 ^ (n.factorization 2)`.
* `(1/x) * x^(2^k) / (1 - 2*x^(2^(k+1))) = Sum_{j>=0} 2^j * x^(2^k*(2j+1) - 1)`, so A082392(n) is
  the sum of `2^j` over the pairs `(k, j)` with `2^k * (2j+1) = n + 1`; both `k` and `j` are at
  most `n + 1`, which gives the finite double sum `b`.
* The identity is stated for every `n ≥ 1`, the offset of A274139, in ℕ.

What changed. The right side is now `2 * b (n - 1) ^ 2`, that is `2*A082392(n-1)^2`, where the
former edition had `2 * b n ^ 2` as the formula line prints it. The printed line pairs the two
sequences by their own indices although A274139 starts at 1 and A082392 at 0, and it fails at
`n = 2` (`a(2) = 2`, `2*A082392(2)^2 = 8`), which is all that the disproof of the former
edition used. Term by term the data agree with the index shifted by one: 2 = 2*1^2, 2 = 2*1^2,
8 = 2*2^2, 2 = 2*1^2, 32 = 2*4^2, 8 = 2*2^2. This shifted identity is the corrected form named
by the project's review of the former edition and by the notes of that edition itself.
-/

namespace OMA.S_oeis_a274139_c2

/-- A000265(n): the odd part of `n`. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ (n.factorization 2)

/-- A274139(n) = 2^A000265(n). -/
def a (n : ℕ) : ℕ := 2 ^ oddPart n

/-- A082392(n): the coefficient of `x^n` in `(1/x) * Σ_{k ≥ 0} x^(2^k) / (1 - 2 x^(2^(k+1)))`,
i.e. the sum of `2^j` over the ways to write `n + 1 = 2^k * (2j + 1)`. -/
def b (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
    if 2 ^ k * (2 * j + 1) = n + 1 then 2 ^ j else 0

/-- The formula of A274139 with the index of A082392 shifted by one: `a(n) = 2*A082392(n-1)^2`
for `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = 2 * b (n - 1) ^ 2 := by
  sorry

end OMA.S_oeis_a274139_c2
