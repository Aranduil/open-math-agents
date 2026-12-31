-- corrects: mo-252088
import Mathlib

/-!
# Bifix-free words satisfy their recurrence for all alphabet sizes and lengths

Source: https://mathoverflow.net/questions/252088
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Corrected edition of `mo-252088`, which checked the recurrence for the number `a q n` of
bifix-free words of length `n` over a `q`-letter alphabet only for `q = 2, 1 <= n <= 8` and
`q = 3, 1 <= n <= 5`. This edition keeps the exact same definition `a` and states the
recurrence for all alphabet sizes `q : ℕ` and all lengths `n ≥ 1`:
`a q 1 = q`, `a q (2m + 1) = q * a q (2m)` (`m ≥ 1`), and `a q (2m) = q * a q (2m - 1) - a q m`
(`m ≥ 1`).

Not formalized: questions Q1 and Q2 of the post (whether the functional equation
`f(x) = qx + qx f(x) - f(x^2)` has a simpler closed-form expression without an infinite sum).
-/

namespace OMA.S_mo_252088_c2

/-- Number of bifix-free words of length `n` over `q` letters: no `k` with `0 < k < n`
such that the first `k` letters equal the last `k` letters. -/
def a (q n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin q)).filter
    (fun w => ∀ k < n, 0 < k → ∃ i j : Fin n,
      i.val < k ∧ j.val = n - k + i.val ∧ w i ≠ w j)).card

theorem main :
    ∀ q n : ℕ, 1 ≤ n →
      a q n = (if n = 1 then q else q * a q (n - 1) - (if n % 2 = 0 then a q (n / 2) else 0)) := by
  sorry

end OMA.S_mo_252088_c2
