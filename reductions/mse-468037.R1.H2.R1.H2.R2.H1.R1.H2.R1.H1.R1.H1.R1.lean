import OMAReductions.R_mse_468037_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_mse_468037_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k m : ℕ, k ≤ 75 → k % 4 = 1 → k % 20 ≠ 9 → Nat.Coprime 101 m →
    Odd (101 ^ k * m ^ 2) → 51 ∣ m → ¬ 9 ∣ m → ¬ 289 ∣ m →
    13 ∣ m → 307 ∣ m → (169 ∣ m ∨ 307 ^ 2 ∣ m) → (¬ 5 ∣ m) →
    ¬ Nat.Perfect (101 ^ k * m ^ 2)

def H2 : Prop :=
  ∀ k m : ℕ, 75 < k → k ≤ 150 → k % 4 = 1 → k % 20 ≠ 9 → Nat.Coprime 101 m →
    Odd (101 ^ k * m ^ 2) → 51 ∣ m → ¬ 9 ∣ m → ¬ 289 ∣ m →
    13 ∣ m → 307 ∣ m → (169 ∣ m ∨ 307 ^ 2 ∣ m) → (¬ 5 ∣ m) →
    ¬ Nat.Perfect (101 ^ k * m ^ 2)

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k m hhi
  by_cases h : k ≤ 75
  · exact h1 k m h
  · exact h2 k m (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_468037_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1
