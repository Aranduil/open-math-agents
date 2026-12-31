import OMAReductions.R_oeis_a379151_R2_H1_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a379151_R2_H1_R1_H2_R1_H2_R1

open Finset Filter Asymptotics

def H1 : Prop :=
  ∀ m : ℕ, 600 < m → m ≤ 1200 → Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
            ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) / (n : ℝ) ^ 2)
      atTop (nhds 0)

def H2 : Prop :=
  ∀ m : ℕ, 1200 < m → Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
            ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) / (n : ℝ) ^ 2)
      atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_oeis_a379151_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1200
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a379151_R2_H1_R1_H2_R1_H2_R1
