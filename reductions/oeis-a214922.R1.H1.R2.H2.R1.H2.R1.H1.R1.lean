import OMAReductions.R_oeis_a214922_R1_H1_R2_H2_R1_H2_R1

/-!
Bisect H1 band (425, 850] at k = 637.
-/

namespace OMA.R_oeis_a214922_R1_H1_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 425 < k → k ≤ 637 → ∀ S : Finset ℕ,
    (∀ m ∈ S, 4000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = 2 ∧
      ¬ ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 3) → S.card < k

def H2 : Prop :=
  ∀ k : ℕ, 637 < k → k ≤ 850 → ∀ S : Finset ℕ,
    (∀ m ∈ S, 4000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = 2 ∧
      ¬ ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 3) → S.card < k

theorem main : H1 → H2 → OMA.R_oeis_a214922_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 637
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a214922_R1_H1_R2_H2_R1_H2_R1_H1_R1
