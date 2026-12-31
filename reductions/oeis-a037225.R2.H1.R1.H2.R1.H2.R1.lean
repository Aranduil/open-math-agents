import OMAReductions.R_oeis_a037225_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a037225_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → (∃ d : ℕ, d ∣ 2 * n + 1 ∧ 1 < d ∧ d < 2 * n + 1) →
    ¬ (2 * n + 1).totient ∣ 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → (∃ d : ℕ, d ∣ 2 * n + 1 ∧ 1 < d ∧ d < 2 * n + 1) →
    ¬ (2 * n + 1).totient ∣ 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a037225_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a037225_R2_H1_R1_H2_R1_H2_R1
