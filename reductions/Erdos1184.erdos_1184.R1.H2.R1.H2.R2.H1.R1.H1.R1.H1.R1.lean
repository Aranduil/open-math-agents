import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2_H1_R1_H1_R1

/-!
Bisect H1 band (0, 150] at b = 75.
-/

namespace OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

open Filter MeasureTheory
open scoped BigOperators

def H1 : Prop :=
  ∀ b : ℕ, 0 < b → b ≤ 75 → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n ≤ k ^ 2 →
    |((∑ p ∈ (Finset.Ioc k (n + k)).filter Nat.Prime, ((n + k) / p - n / p) : ℕ) : ℝ) / k -
      Real.log (Real.log (n : ℝ) / Real.log (k : ℝ))| ≤ 1 / (b : ℝ)

def H2 : Prop :=
  ∀ b : ℕ, 75 < b → b ≤ 150 → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n ≤ k ^ 2 →
    |((∑ p ∈ (Finset.Ioc k (n + k)).filter Nat.Prime, ((n + k) / p - n / p) : ℕ) : ℝ) / k -
      Real.log (Real.log (n : ℝ) / Real.log (k : ℝ))| ≤ 1 / (b : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 b hlo hhi
  by_cases h : b ≤ 75
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
