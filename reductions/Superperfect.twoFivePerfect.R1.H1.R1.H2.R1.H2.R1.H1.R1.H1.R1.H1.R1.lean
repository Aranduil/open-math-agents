import OMAReductions.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at t = 75.
-/

namespace OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ t u : ℕ, t ≤ 75 → (10 * 1 + 1).Prime → (10 * 1 + 1).Coprime u → 1 < u →
    σ 1 (((2000 * (1 : ℕ) ^ 4 + 1000 * (1 : ℕ) ^ 3 + 200 * (1 : ℕ) ^ 2 + 20 * 1 + 1) *
      ∑ j ∈ Finset.range (t + 1), (10 * 1 + 1) ^ (5 * j)) * σ 1 u) ≠
      (10 * 1 + 1) ^ (5 * t + 4) * u

def H2 : Prop :=
  ∀ t u : ℕ, 75 < t → t ≤ 150 → (10 * 1 + 1).Prime → (10 * 1 + 1).Coprime u → 1 < u →
    σ 1 (((2000 * (1 : ℕ) ^ 4 + 1000 * (1 : ℕ) ^ 3 + 200 * (1 : ℕ) ^ 2 + 20 * 1 + 1) *
      ∑ j ∈ Finset.range (t + 1), (10 * 1 + 1) ^ (5 * j)) * σ 1 u) ≠
      (10 * 1 + 1) ^ (5 * t + 4) * u

theorem main : H1 → H2 → OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 t u hhi
  by_cases h : t ≤ 75
  · exact h1 t u h
  · exact h2 t u (Nat.lt_of_not_ge h) hhi

end OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
