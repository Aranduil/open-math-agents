import OMAReductions.R_oeis_a087670_R1_H1_R1

namespace OMA.R_oeis_a087670_R1_H1_R1_H1_R1

open OMA.S_oeis_a087670

/-- Detect a canceling digit whenever the numerator becomes divisible by
three by the sixteenth update. -/
def H1 : Prop := ∀ u : ℕ, ¬ 3 ∣ u →
  (¬ ∀ i ≤ 16, ¬ 3 ∣ ((fun v : ℕ => v * (v / 3))^[i] u)) →
  ∃ t : ℕ, (((fun v : ℕ => v * (v / 3))^[t] u) / 3) % 3 = 0

/-- The base-three conjecture remains for the reachable numerators in the
surviving classes. The attached count gives `2^17` classes out of `3^17`. -/
def H2 : Prop := ∀ u : ℕ, (∀ i ≤ 16, ¬ 3 ∣ ((fun v : ℕ => v * (v / 3))^[i] u)) →
  (∃ n k : ℕ, 0 < n ∧ b n k = (u : ℚ) / 3) →
  ∃ t : ℕ, (((fun v : ℕ => v * (v / 3))^[t] u) / 3) % 3 = 0

theorem main : H1 → H2 → OMA.R_oeis_a087670_R1_H1_R1.H1 := by
  intro prompt remaining u hu reachable
  by_cases h : ∀ i ≤ 16, ¬ 3 ∣ ((fun v : ℕ => v * (v / 3))^[i] u)
  · exact remaining u h reachable
  · exact prompt u hu h

end OMA.R_oeis_a087670_R1_H1_R1_H1_R1
