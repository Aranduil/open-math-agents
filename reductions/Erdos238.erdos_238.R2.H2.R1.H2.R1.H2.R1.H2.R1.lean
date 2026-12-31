import OMAReductions.R_Erdos238_erdos_238_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos238.erdos_238.R2.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos238.erdos_238.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Finset Filter
open scoped Topology
open OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (A b : ℕ), A % 2 = 0 → A % 2 ≠ 0 → let M := fun n : ℕ => n * 2^n
    let D := 2 * (A + 1)
    let B := fun n x : ℕ =>
      ((range (D*n*n)).filter fun i =>
        Nat.Prime (x + i) ∧ ∃ d ∈ Icc 1 b, Nat.Prime (x + i + d)).card
    let Q := fun n x : ℕ =>
      ((range (2^n)).filter fun j =>
        x ≤ Nat.nth Nat.Prime j ∧ Nat.nth Nat.Prime j < x + D*n*n).card
    ∀ r : ℕ, Tendsto (fun n =>
      (∑ x ∈ range (M n), ((Q n x : ℝ) / n - D) * ((B n x).choose r : ℝ)) / (M n : ℝ))
      atTop (𝓝 0)

/-- Second half. -/
def H2 : Prop :=
  ∀ (A b : ℕ), A % 2 ≠ 0 → A % 2 ≠ 0 → let M := fun n : ℕ => n * 2^n
    let D := 2 * (A + 1)
    let B := fun n x : ℕ =>
      ((range (D*n*n)).filter fun i =>
        Nat.Prime (x + i) ∧ ∃ d ∈ Icc 1 b, Nat.Prime (x + i + d)).card
    let Q := fun n x : ℕ =>
      ((range (2^n)).filter fun j =>
        x ≤ Nat.nth Nat.Prime j ∧ Nat.nth Nat.Prime j < x + D*n*n).card
    ∀ r : ℕ, Tendsto (fun n =>
      (∑ x ∈ range (M n), ((Q n x : ℝ) / n - D) * ((B n x).choose r : ℝ)) / (M n : ℝ))
      atTop (𝓝 0)

theorem main : H1 → H2 →
    OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A b
  by_cases hc : A % 2 = 0
  · exact @h1 A b hc
  · exact @h2 A b hc

end OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R1_H2_R1_H2_R1
