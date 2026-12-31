import OMAReductions.R_oeis_a215174_R2_H4_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_oeis_a215174_R2_H4_R1_H2_R1

open Finset OMA.S_oeis_a215174

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → 9 ≤ m.primeFactors.card →
    (¬ 4 ∣ m) → (∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) →
    IsA214723 m → m % 10 ≠ 0 →
    ∃ t : ℕ, t < m ∧ t.primeFactors.card = m.primeFactors.card ∧ IsA214723 t ∧ t % 10 = 0

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → 9 ≤ m.primeFactors.card →
    (¬ 4 ∣ m) → (∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) →
    IsA214723 m → m % 10 ≠ 0 →
    ∃ t : ℕ, t < m ∧ t.primeFactors.card = m.primeFactors.card ∧ IsA214723 t ∧ t % 10 = 0

theorem main : H1 → H2 → OMA.R_oeis_a215174_R2_H4_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a215174_R2_H4_R1_H2_R1
