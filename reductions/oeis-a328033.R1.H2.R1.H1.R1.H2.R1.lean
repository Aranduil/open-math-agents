import OMAReductions.R_oeis_a328033_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 22.
-/

namespace OMA.R_oeis_a328033_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 11 < k → k ≤ 22 → k ≤ 20 → ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ¬ 2 ∣ m ∧ ∀ p a : ℕ, p.Prime → 0 < a → p ^ a ∣ m → p ∣ k ^ m + (k - 1) ∧ p ^ a ∣ (k - 1) ^ (p - 1) - 1

def H2 : Prop :=
  ∀ k : ℕ, 22 < k → k ≤ 20 → ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ¬ 2 ∣ m ∧ ∀ p a : ℕ, p.Prime → 0 < a → p ^ a ∣ m → p ∣ k ^ m + (k - 1) ∧ p ^ a ∣ (k - 1) ^ (p - 1) - 1

theorem main : H1 → H2 → OMA.R_oeis_a328033_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 22
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a328033_R1_H2_R1_H1_R1_H2_R1
