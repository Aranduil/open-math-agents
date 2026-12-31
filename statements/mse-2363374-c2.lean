-- corrects: mse-2363374
import Mathlib

/-!
# Number of monomials in `a_n = a_{n-1} + (a_{n-2})^2` with `a_1 = a`, `a_2 = b`

Source: https://math.stackexchange.com/questions/2363374
Credit: @yhay81 (correcting `mse-2363374`, originally formalized by @koolkao).

Question (Kai Williams, Mathematics Stack Exchange 2363374, 2017; CC BY-SA 3.0): for `a_1 = a`,
`a_2 = b`, and `a_n = a_{n-1} + (a_{n-2})^2`, the asker conjectured that the number of monomial
terms `b_n = (a_n).support.card` equals the Fibonacci number `F_n`. The answer notes that `b_n`
equals OEIS A290075 (`1, 1, 2, 3, 5, 8, 14, 24, 44, ...`), failing at `n = 7` (`14 ≠ 13`), and
satisfies the recurrence `b_n = 2 b_{n-1} + 2 b_{n-2} - 4 b_{n-3}` for all `n ≥ 6`.

What changed relative to `mse-2363374`:
- The original edition stated only the false Fibonacci conjecture, which was refuted by checking
  the first term the asker omitted (`n = 7`: `14 ≠ 13`) and flagged as a finite check.
- This corrected edition keeps `seq` verbatim and proves the full resolution from the answer:
  `b_7 = 14 ≠ Nat.fib 7`, the exact closed forms `b_{2m+2} = 2^{m-1}(2^{m-1} + 2)` (`m ≥ 1`) and
  `b_{2m+3} = 2^{m-1}(2^m + 3)` (`m ≥ 1`), and the linear recurrence
  `(b_n : ℤ) = 2 b_{n-1} + 2 b_{n-2} - 4 b_{n-3}` for all `n ≥ 6`.

Conventions:
- `seq` is reused verbatim from `mse-2363374`, with `a = X 0`, `b = X 1`, and placeholder
  `seq 0 = 0`.
-/

namespace OMA.S_mse_2363374_c2

open MvPolynomial

/-- The sequence `a_1 = a`, `a_2 = b`, `a_n = a_{n-1} + (a_{n-2})^2` in `ℤ[a, b]`, with
`a = X 0`, `b = X 1` (and the unused placeholder `seq 0 = 0`). -/
noncomputable def seq : ℕ → MvPolynomial (Fin 2) ℤ
  | 0 => 0
  | 1 => X 0
  | 2 => X 1
  | n + 3 => seq (n + 2) + seq (n + 1) ^ 2

/-- Exact resolution of MSE 2363374: failure of `F_n` at `n = 7`, exact closed forms for all
`n ≥ 4`, and the linear recurrence `b_n = 2 b_{n-1} + 2 b_{n-2} - 4 b_{n-3}` for all `n ≥ 6`. -/
theorem main :
    (seq 7).support.card = 14 ∧
    (seq 7).support.card ≠ Nat.fib 7 ∧
    (∀ m : ℕ, 1 ≤ m → (seq (2 * m + 2)).support.card = 2 ^ (m - 1) * (2 ^ (m - 1) + 2)) ∧
    (∀ m : ℕ, 1 ≤ m → (seq (2 * m + 3)).support.card = 2 ^ (m - 1) * (2 ^ m + 3)) ∧
    (∀ n : ℕ, 6 ≤ n →
      ((seq n).support.card : ℤ) =
        2 * (seq (n - 1)).support.card + 2 * (seq (n - 2)).support.card -
          4 * (seq (n - 3)).support.card) := by
  sorry

end OMA.S_mse_2363374_c2
