import OMAReductions.R_mse_4632595_R2_H2_R1_H2_R1

/-!
Refine H2 at m = 1320.
-/

namespace OMA.R_mse_4632595_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 660 < m → m ≤ 1320 → ¬ 2 ∣ m → ¬ 3 ∣ m →
    ∃ n : ℕ, 1 ≤ n ∧ (Nat.fib (m + n) - Nat.fib n).Prime

def H2 : Prop :=
  ∀ m : ℕ, 1320 < m → ¬ 2 ∣ m → ¬ 3 ∣ m →
    ∃ n : ℕ, 1 ≤ n ∧ (Nat.fib (m + n) - Nat.fib n).Prime

theorem main : H1 → H2 → OMA.R_mse_4632595_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1320
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_mse_4632595_R2_H2_R1_H2_R1_H2_R1
