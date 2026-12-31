import OMAReductions.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at q = 150.
-/

namespace OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ q m : ℕ, q ≤ 150 → q.Prime → q % 404 = 201 → 1009 ≤ q → q.Coprime m →
    Odd (q * m ^ 2) → Nat.Perfect (q * m ^ 2) →
    101 ∣ m → ¬ 101 ^ 2 ∣ m → 10303 ∣ m → q ∣ σ 1 (m ^ 2) → False

def H2 : Prop :=
  ∀ q m : ℕ, 150 < q → q ≤ 300 → q.Prime → q % 404 = 201 → 1009 ≤ q → q.Coprime m →
    Odd (q * m ^ 2) → Nat.Perfect (q * m ^ 2) →
    101 ∣ m → ¬ 101 ^ 2 ∣ m → 10303 ∣ m → q ∣ σ 1 (m ^ 2) → False

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q m hhi
  by_cases h : q ≤ 150
  · exact h1 q m h
  · exact h2 q m (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
