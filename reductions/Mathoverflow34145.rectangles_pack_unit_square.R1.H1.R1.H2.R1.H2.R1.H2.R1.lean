import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at N = 1460.
-/

namespace OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Mathoverflow34145

def H1 : Prop :=
  ∀ N : ℕ, 730 < N → N ≤ 1460 → ∃ (x y : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ n → n < N →
        0 ≤ x n ∧ x n + 1 / (n + 1 : ℝ) ≤ 1 ∧
        (1 / 2 : ℝ) ≤ y n ∧ y n + 1 / (n + 2 : ℝ) ≤ 1) ∧
      (∀ m n : ℕ, 1 ≤ m → m < N → 1 ≤ n → n < N → m ≠ n →
        x m + 1 / (m + 1 : ℝ) ≤ x n ∨ x n + 1 / (n + 1 : ℝ) ≤ x m ∨
        y m + 1 / (m + 2 : ℝ) ≤ y n ∨ y n + 1 / (n + 2 : ℝ) ≤ y m)

def H2 : Prop :=
  ∀ N : ℕ, 1460 < N → ∃ (x y : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ n → n < N →
        0 ≤ x n ∧ x n + 1 / (n + 1 : ℝ) ≤ 1 ∧
        (1 / 2 : ℝ) ≤ y n ∧ y n + 1 / (n + 2 : ℝ) ≤ 1) ∧
      (∀ m n : ℕ, 1 ≤ m → m < N → 1 ≤ n → n < N → m ≠ n →
        x m + 1 / (m + 1 : ℝ) ≤ x n ∨ x n + 1 / (n + 1 : ℝ) ≤ x m ∨
        y m + 1 / (m + 2 : ℝ) ≤ y n ∨ y n + 1 / (n + 2 : ℝ) ≤ y m)

theorem main : H1 → H2 → OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 1460
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1_H1_R1_H2_R1_H2_R1_H2_R1
