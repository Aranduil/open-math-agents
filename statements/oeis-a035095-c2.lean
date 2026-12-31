-- corrects: oeis-a035095
import Mathlib

/-!
Source: https://oeis.org/A035095
Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Formalization: AI-generated

Thomas Ordowski's conjecture concerns the least prime congruent to 1 modulo
the given prime. We use zero-based prime indices. The separate quadratic
upper bound is a sufficient condition and is omitted.
-/

namespace OMA.S_oeis_a035095_c2

/-- Smallest prime congruent to 1 modulo the `n`-th prime (`A035095`). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | Nat.Prime p ∧ p % Nat.nth Nat.Prime n = 1}

/-- `q` is the greatest prime factor of `m`. -/
def IsGreatestPrimeFactor (q m : ℕ) : Prop :=
  Nat.Prime q ∧ q ∣ m ∧ ∀ r : ℕ, Nat.Prime r → r ∣ m → r ≤ q

/-- Smallest prime `p` whose predecessor `p - 1` has greatest prime factor `q`. -/
noncomputable def smallestPrimeWithGpf (q : ℕ) : ℕ :=
  sInf {p : ℕ | Nat.Prime p ∧ IsGreatestPrimeFactor q (p - 1)}

theorem main :
    ∀ n : ℕ, a n = smallestPrimeWithGpf (Nat.nth Nat.Prime n) := by
  sorry

end OMA.S_oeis_a035095_c2
