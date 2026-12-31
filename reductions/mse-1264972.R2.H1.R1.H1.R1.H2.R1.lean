import OMAReductions.R_mse_1264972_R2_H1_R1_H1_R1

/-!
Refine H2 at m = 300.
-/

namespace OMA.R_mse_1264972_R2_H1_R1_H1_R1_H2_R1

open scoped Nat Polynomial
open Polynomial Finset Filter Topology MeasureTheory intervalIntegral

def H1 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → m ≤ 300 → Irrational (∫ t in (0 : ℝ)..1,
      t * Real.sin (-Real.sqrt m * Real.log t) / (Real.sqrt m * (1 - t)))

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 300 → Irrational (∫ t in (0 : ℝ)..1,
      t * Real.sin (-Real.sqrt m * Real.log t) / (Real.sqrt m * (1 - t)))

theorem main : H1 → H2 → OMA.R_mse_1264972_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 300
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_mse_1264972_R2_H1_R1_H1_R1_H2_R1
