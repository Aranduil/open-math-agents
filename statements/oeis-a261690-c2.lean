-- corrects: oeis-a261690
import Mathlib

/-!
Source: https://oeis.org/A261690
Credit: @lightsmite
Formalization: AI-generated

Does Shevelev's (n-1)/3 conjecture imply the Collatz conjecture?
The source also proposes the premise itself. This material implication
would hold if the premise were false. The permutation question is separate.
Iteration zero is allowed at 1. The conclusion excludes the fixed point 0.
-/

namespace OMA.S_oeis_a261690_c2

/-- One step of the (n-1)/3-iteration: `(n-1)/3` if `n ≡ 1 (mod 3)` and `(n-1)/3` is not divisible
by 3, otherwise `2n`. -/
def step (n : ℕ) : ℕ :=
  if n % 3 = 1 ∧ ¬ 3 ∣ (n - 1) / 3 then (n - 1) / 3 else 2 * n

def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

theorem main :
    (∀ n : ℕ, ¬ 3 ∣ n → ∃ m : ℕ, step^[m] n = 1) →
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, collatz^[m] n = 1 := by
  sorry

end OMA.S_oeis_a261690_c2
