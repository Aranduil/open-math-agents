import OMAReductions.R_arxiv_2303_02832_R2_H2_R1_H1_R1

/-!
Bisect H1 at j = 75.
-/

namespace OMA.R_arxiv_2303_02832_R2_H2_R1_H1_R1_H1_R1

open OMA.S_arxiv_2303_02832
open scoped BigOperators
open OMA.S_arxiv_2303_02832

def H1 : Prop :=
  ∀ j n : ℕ, j ≤ 75 → 2 ≤ j → 2 ≤ n → ∀ z : ℤ, 3 ≤ z →
    (fun r : ℝ => Real.exp (r - 1))^[j-1] (z : ℝ) < (h 1 n : ℝ) →
      h j n ≠ (z : ℚ)

def H2 : Prop :=
  ∀ j n : ℕ, 75 < j → j ≤ 150 → 2 ≤ j → 2 ≤ n → ∀ z : ℤ, 3 ≤ z →
    (fun r : ℝ => Real.exp (r - 1))^[j-1] (z : ℝ) < (h 1 n : ℝ) →
      h j n ≠ (z : ℚ)

theorem main : H1 → H2 → OMA.R_arxiv_2303_02832_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 j n hhi
  by_cases h : j ≤ 75
  · exact h1 j n h
  · exact h2 j n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2303_02832_R2_H2_R1_H1_R1_H1_R1
