import OMAReductions.R_oeis_a328033_R1_H2_R1_H1_R1

/-!
Bisect H1 band (2, 11] at k = 6.
-/

namespace OMA.R_oeis_a328033_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 2 < k → k ≤ 6 → ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ¬ 2 ∣ m ∧ ∀ p a : ℕ, p.Prime → 0 < a → p ^ a ∣ m → p ∣ k ^ m + (k - 1) ∧ p ^ a ∣ (k - 1) ^ (p - 1) - 1

def H2 : Prop :=
  ∀ k : ℕ, 6 < k → k ≤ 11 → ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ¬ 2 ∣ m ∧ ∀ p a : ℕ, p.Prime → 0 < a → p ^ a ∣ m → p ∣ k ^ m + (k - 1) ∧ p ^ a ∣ (k - 1) ^ (p - 1) - 1

theorem main : H1 → H2 → OMA.R_oeis_a328033_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 6
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a328033_R1_H2_R1_H1_R1_H1_R1
