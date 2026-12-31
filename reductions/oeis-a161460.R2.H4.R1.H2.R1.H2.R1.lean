import OMAReductions.R_oeis_a161460_R2_H4_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_oeis_a161460_R2_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a161460

def H1 : Prop :=
  ∀ k : ℕ, 600 < k → k ≤ 1200 → ¬ IsSquare k → ¬ IsSquare (k + 1) →
    4 ≤ (Nat.divisors k).card → 4 ≤ (Nat.divisors (k + 1)).card →
    8 < max (Nat.divisors k).card (Nat.divisors (k + 1)).card →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧
      (Nat.divisors m).card = (Nat.divisors k).card ∧
      (Nat.divisors (m + 1)).card = (Nat.divisors (k + 1)).card

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → ¬ IsSquare k → ¬ IsSquare (k + 1) →
    4 ≤ (Nat.divisors k).card → 4 ≤ (Nat.divisors (k + 1)).card →
    8 < max (Nat.divisors k).card (Nat.divisors (k + 1)).card →
    ∃ m : ℕ, 0 < m ∧ m ≠ k ∧
      (Nat.divisors m).card = (Nat.divisors k).card ∧
      (Nat.divisors (m + 1)).card = (Nat.divisors (k + 1)).card

theorem main : H1 → H2 → OMA.R_oeis_a161460_R2_H4_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a161460_R2_H4_R1_H2_R1_H2_R1
