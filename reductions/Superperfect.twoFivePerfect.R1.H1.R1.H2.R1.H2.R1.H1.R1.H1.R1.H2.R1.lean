import OMAReductions.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at t = 300.
-/

namespace OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ t u : ℕ, 150 < t → t ≤ 300 → t ≤ 300 → (10 * 1 + 1).Prime → (10 * 1 + 1).Coprime u → 1 < u →
    σ 1 (((2000 * (1 : ℕ) ^ 4 + 1000 * (1 : ℕ) ^ 3 + 200 * (1 : ℕ) ^ 2 + 20 * 1 + 1) *
      ∑ j ∈ Finset.range (t + 1), (10 * 1 + 1) ^ (5 * j)) * σ 1 u) ≠
      (10 * 1 + 1) ^ (5 * t + 4) * u

def H2 : Prop :=
  ∀ t u : ℕ, 300 < t → t ≤ 300 → (10 * 1 + 1).Prime → (10 * 1 + 1).Coprime u → 1 < u →
    σ 1 (((2000 * (1 : ℕ) ^ 4 + 1000 * (1 : ℕ) ^ 3 + 200 * (1 : ℕ) ^ 2 + 20 * 1 + 1) *
      ∑ j ∈ Finset.range (t + 1), (10 * 1 + 1) ^ (5 * j)) * σ 1 u) ≠
      (10 * 1 + 1) ^ (5 * t + 4) * u

theorem main : H1 → H2 → OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 t u hlo
  by_cases h : t ≤ 300
  · exact h1 t u hlo h
  · exact h2 t u (Nat.lt_of_not_ge h)

end OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
