import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma BigOperators

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Odd m → ¬ 3 ∣ m → 33 ≤ m.primeFactors.card → σ 1 (m ^ 2) ≠ 3 * m ^ 2

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Odd m → ¬ 3 ∣ m → 33 ≤ m.primeFactors.card → σ 1 (m ^ 2) ≠ 3 * m ^ 2

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1
