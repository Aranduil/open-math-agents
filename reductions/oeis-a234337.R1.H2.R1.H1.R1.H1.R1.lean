import OMAReductions.R_oeis_a234337_R1_H2_R1_H1_R1

/-!
Bisect H1 at b = 75.
-/

namespace OMA.R_oeis_a234337_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 75 → b = 2 ∨ b = 3 ∨ b = 4 → ∀ n : ℕ, 40 < n →
    ∃ k, 0 < k ∧ k < n - 2 ∧ (b ^ k + b ^ (Nat.totient (n - k) / 2) - 1).Prime

def H2 : Prop :=
  ∀ b : ℕ, 75 < b → b ≤ 150 → b = 2 ∨ b = 3 ∨ b = 4 → ∀ n : ℕ, 40 < n →
    ∃ k, 0 < k ∧ k < n - 2 ∧ (b ^ k + b ^ (Nat.totient (n - k) / 2) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234337_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 b hhi
  by_cases h : b ≤ 75
  · exact h1 b h
  · exact h2 b (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a234337_R1_H2_R1_H1_R1_H1_R1
