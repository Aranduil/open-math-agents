import OMAReductions.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k t u : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → 2 ≤ k → (10 * k + 1).Prime → (10 * k + 1).Coprime u → 1 < u →
    σ 1 (((2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) *
      ∑ j ∈ Finset.range (t + 1), (10 * k + 1) ^ (5 * j)) * σ 1 u) ≠
      (10 * k + 1) ^ (5 * t + 4) * u

def H2 : Prop :=
  ∀ k t u : ℕ, 300 < k → k ≤ 300 → 2 ≤ k → (10 * k + 1).Prime → (10 * k + 1).Coprime u → 1 < u →
    σ 1 (((2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) *
      ∑ j ∈ Finset.range (t + 1), (10 * k + 1) ^ (5 * j)) * σ 1 u) ≠
      (10 * k + 1) ^ (5 * t + 4) * u

theorem main : H1 → H2 → OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k t u hlo
  by_cases h : k ≤ 300
  · exact h1 k t u hlo h
  · exact h2 k t u (Nat.lt_of_not_ge h)

end OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
