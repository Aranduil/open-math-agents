-- corrects: oeis-a091338
import Mathlib

/-!
# OEIS A091338: Kronecker symbol (3/n) (corrected edition)

Source: https://oeis.org/A091338 (A. H. M. Smeets).
Credit: @yhay81

Correction of `oeis-a091338`: the parent statement transcribed the last clause of Smeets's
conjecture with the typo `a (24 * n + 16) = -a (12 * n + 4)`, which fails at `n = 0`
(`a 16 = 1` and `a 4 = 1`). This corrected edition changes only the final clause to
`a (24 * n + 16) = -a (12 * n + 8)`; all definitions (`kron2`, `kronecker`, `a`) and all
seven other clauses are kept verbatim.
-/

namespace OMA.S_oeis_a091338_c2

/-- The Kronecker symbol `(a/2)`. -/
def kron2 (a : ℤ) : ℤ :=
  if a % 2 = 0 then 0 else if a % 8 = 1 ∨ a % 8 = 7 then 1 else -1

/-- The Kronecker symbol `(a/n)` for `n : ℕ`. -/
def kronecker (a : ℤ) : ℕ → ℤ
  | 0 => if a = 1 ∨ a = -1 then 1 else 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then kron2 a * kronecker a ((n + 1) / 2) else jacobiSym a (n + 1)
decreasing_by omega

/-- `a(n) = (3/n)`. -/
def a (n : ℕ) : ℤ := kronecker 3 n

/-- The conjecture of A.H.M. Smeets, all clauses together. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ n % 3 = 0)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (n % 12 = 1 ∨ n % 12 = 11 ∨ n % 48 = 4 ∨ n % 48 = 44) → a n = 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      (n % 12 = 5 ∨ n % 12 = 7 ∨ n % 48 = 20 ∨ n % 48 = 28) → a n = -1) ∧
    a 2 = -1 ∧
    (∀ n : ℕ, a (12 * n + 10) = -a (12 * n + 2)) ∧
    (∀ n : ℕ, a (12 * n + 14) = a (12 * n + 10)) ∧
    (∀ n : ℕ, a (24 * n + 8) = -a (12 * n + 4)) ∧
    (∀ n : ℕ, a (24 * n + 16) = -a (12 * n + 8)) := by
  sorry

end OMA.S_oeis_a091338_c2
