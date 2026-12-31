import OMAReductions.R_oeis_a379151_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at m = 450.
-/

namespace OMA.R_oeis_a379151_R2_H1_R1_H2_R1_H1_R1

open Finset Filter Asymptotics

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 450 → Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
            ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) / (n : ℝ) ^ 2)
      atTop (nhds 0)

def H2 : Prop :=
  ∀ m : ℕ, 450 < m → m ≤ 600 → Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
          Real.sin (2 * Real.pi * (2 * m + 1 : ℝ) *
            ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))) / (n : ℝ) ^ 2)
      atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_oeis_a379151_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 450
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a379151_R2_H1_R1_H2_R1_H1_R1
