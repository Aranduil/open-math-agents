import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma BigOperators

def H1 : Prop :=
  ∀ m k : ℕ, 600 < m → m ≤ 1200 → Odd m → Odd k → 5 ≤ k → 54 ≤ m.primeFactors.card →
    σ 1 (m ^ 2) ≠ k * m ^ 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in

def H2 : Prop :=
  ∀ m k : ℕ, 1200 < m → Odd m → Odd k → 5 ≤ k → 54 ≤ m.primeFactors.card →
    σ 1 (m ^ 2) ≠ k * m ^ 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m k hlo
  by_cases h : m ≤ 1200
  · exact h1 m k hlo h
  · exact h2 m k (Nat.lt_of_not_ge h)

end OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
