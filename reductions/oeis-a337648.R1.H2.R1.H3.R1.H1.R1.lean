import OMAReductions.R_oeis_a337648_R1_H2_R1_H3_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a337648_R1_H2_R1_H3_R1_H1_R1

open OMA.S_oeis_a337648

def H1 : Prop :=
  ∀ p i : ℕ, p ≤ 150 → p.Prime → p ≠ 7 → 3 ≤ i → p ∣ A336957 i →
    (∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j) →
    ∃ r : ℕ, r.Prime ∧ r ≤ 3 ∧ r ∣ A336957 (i - 1) ∧ ¬ r ∣ A336957 (i - 2)

def H2 : Prop :=
  ∀ p i : ℕ, 150 < p → p ≤ 300 → p.Prime → p ≠ 7 → 3 ≤ i → p ∣ A336957 i →
    (∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j) →
    ∃ r : ℕ, r.Prime ∧ r ≤ 3 ∧ r ∣ A336957 (i - 1) ∧ ¬ r ∣ A336957 (i - 2)

theorem main : H1 → H2 → OMA.R_oeis_a337648_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 p i hhi
  by_cases h : p ≤ 150
  · exact h1 p i h
  · exact h2 p i (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a337648_R1_H2_R1_H3_R1_H1_R1
