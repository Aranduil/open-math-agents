import OMAReductions.R_oeis_a214922_R1_H1_R2_H2_R2_H3_R1_H2_R1

/-!
Refine H2 at k = 1700.
-/

namespace OMA.R_oeis_a214922_R1_H1_R2_H2_R2_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 850 < k → k ≤ 1700 → ∀ S : Finset ℕ,
    (∀ m ∈ S, 4000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = 2 ∧
      (∀ t : ℕ, (4 * t + 1) ^ 3 ≤ m → ¬ (m - (4 * t + 1) ^ 3).Prime) ∧
      (∀ t : ℕ, (2 * t) ^ 3 ≤ m → ¬ ((m - (2 * t) ^ 3) / 2).Prime)) →
    S.card < k

def H2 : Prop :=
  ∀ k : ℕ, 1700 < k → ∀ S : Finset ℕ,
    (∀ m ∈ S, 4000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = 2 ∧
      (∀ t : ℕ, (4 * t + 1) ^ 3 ≤ m → ¬ (m - (4 * t + 1) ^ 3).Prime) ∧
      (∀ t : ℕ, (2 * t) ^ 3 ≤ m → ¬ ((m - (2 * t) ^ 3) / 2).Prime)) →
    S.card < k

theorem main : H1 → H2 → OMA.R_oeis_a214922_R1_H1_R2_H2_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1700
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a214922_R1_H1_R2_H2_R2_H3_R1_H2_R1_H2_R1
