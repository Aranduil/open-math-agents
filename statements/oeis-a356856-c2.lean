-- corrects: oeis-a356856
import Mathlib

/-!
OEIS A356856. Relative density among primes.
Source: https://oeis.org/A356856
Credit: @chmillera-hub

The tolerance is a chosen interpretation of the approximate density 0.548.
Both counts include the upper endpoint. Natural cutoffs suffice for integer sets.
-/

namespace OMA.S_oeis_a356856_c2

open Filter

def qualifies (p : ℕ) : Prop :=
  ∃ g : ℕ, IsLeast {h : ℕ | 0 < h ∧ orderOf (h : ZMod p) = p - 1} g ∧ g ∣ p - 1

open Classical in
noncomputable def proportion (x : ℕ) : ℝ :=
  let primes := (Finset.range (x + 1)).filter Nat.Prime
  ((primes.filter qualifies).card : ℝ) / (primes.card : ℝ)

theorem main :
    ∃ δ : ℝ, |δ - 0.548| < 0.005 ∧ Tendsto proportion atTop (nhds δ) := by
  sorry

end OMA.S_oeis_a356856_c2
