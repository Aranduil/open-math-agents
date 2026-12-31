import OMAReductions.R_mse_1264972_R2_H2_R1

/-!
Bisect H1 band (0, 300] at m = 150.
-/

namespace OMA.R_mse_1264972_R2_H2_R1_H1_R1

open scoped Nat Polynomial
open Polynomial Finset Filter Topology MeasureTheory intervalIntegral

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 150 → ¬ IsSquare m →
    Irrational (∫ t in (0 : ℝ)..1,
      (t ^ ((m.sqrt : ℝ) + 2 - Real.sqrt m) - t ^ ((m.sqrt : ℝ) + 2 + Real.sqrt m)) /
        (2 * Real.sqrt m * (1 - t)))

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → ¬ IsSquare m →
    Irrational (∫ t in (0 : ℝ)..1,
      (t ^ ((m.sqrt : ℝ) + 2 - Real.sqrt m) - t ^ ((m.sqrt : ℝ) + 2 + Real.sqrt m)) /
        (2 * Real.sqrt m * (1 - t)))

theorem main : H1 → H2 → OMA.R_mse_1264972_R2_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 150
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_1264972_R2_H2_R1_H1_R1
