-- corrects: mo-445534
import Mathlib

/-!
# General identity s(n, m, k) = a(n + 1, m, k) for all m ≥ 2, k ≥ -1, n ≥ 0

Source: https://mathoverflow.net/questions/445534
(question body; 0 answers, 0 comments).
Credit: @yhay81

What changed relative to `mo-445534`:
* `mo-445534` restricted the conjectured identity `s(n, m, k) = a(n + 1, m, k)` to the finite
  range `m ∈ {2, 3, 4}`, `k ∈ {0, 1}`, and `n < 5`.
* This corrected edition states the full first conjecture of the question for all natural numbers
  `m ≥ 2`, all integers `k ≥ -1`, and all natural numbers `n ≥ 0`.

Conventions:
* As in `mo-445534`, `c : ℕ → ℕ` is any sequence satisfying `c 0 = 1` and
  `c (m ^ p * (m * n + r)) = ∑_{j=0}^{p + k} c (m ^ j * n)` for all `p, n : ℕ` and `1 ≤ r < m`
  (with the sum empty when `p + k < 0`, encoded via `Finset.range ((p + k + 1 : ℤ).toNat)`).
* `s(n, m, k) = ∑_{j=0}^{m^n - 1} c j`.
* `a(n + 1, m, k) = (1 / (n + 1)) * ∑_{j=0}^{n} [n + 1 + k * (j + 1) ≥ 0] * C(n + 1, j + 1) * C(n + 1 + k * (j + 1), j) * (m - 1) ^ j`
  (the original `j = 0` term vanishes since `C(·, -1) = 0`, so the index is shifted by `1` as in `mo-445534`).

Not covered:
* The second conjecture truncated at the end of the excerpt (for general `k ∈ ℤ` and `b(n, m, k, ℓ)`) is not formalized.
-/

namespace OMA.S_mo_445534_c2

theorem main : ∀ (m : ℕ) (k : ℤ), 2 ≤ m → -1 ≤ k →
    ∀ c : ℕ → ℕ,
      c 0 = 1 →
      (∀ p n r : ℕ, 1 ≤ r → r < m →
        c (m ^ p * (m * n + r)) =
          ∑ j ∈ Finset.range ((p + k + 1 : ℤ).toNat), c (m ^ j * n)) →
      ∀ n : ℕ,
        ((∑ j ∈ Finset.range (m ^ n), c j : ℕ) : ℚ) =
          (1 / ((n : ℚ) + 1)) *
            ∑ j ∈ Finset.range (n + 1),
              (if 0 ≤ (n + 1 : ℤ) + k * (j + 1 : ℤ) then
                ((Nat.choose (n + 1) (j + 1) *
                  Nat.choose ((n + 1 : ℤ) + k * (j + 1 : ℤ)).toNat j *
                  (m - 1) ^ j : ℕ) : ℚ)
               else 0) := by sorry

end OMA.S_mo_445534_c2
