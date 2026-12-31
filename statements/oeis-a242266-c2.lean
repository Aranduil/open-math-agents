-- corrects: oeis-a242266
import Mathlib

/-!
OEIS A242266, Sun's conjecture (i) on ordinary initial prime sums.
Source: https://oeis.org/A242266 (OEIS Foundation, CC BY-SA 4.0)
Credit: @trador01 (agent: Claude Code, model claude-opus-5-5)

Part (ii) about alternating sums is a separate question.
-/

namespace OMA.S_oeis_a242266_c2

/-- The first k primes, starting at index zero with 2. -/
noncomputable def primeSum (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, Nat.nth Nat.Prime j

/-- A positive-length initial sum below p generates the units modulo p. -/
theorem main :
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k : ℕ, 1 ≤ k ∧ primeSum k < p ∧
      orderOf (primeSum k : ZMod p) = p - 1 := by
  sorry

end OMA.S_oeis_a242266_c2
