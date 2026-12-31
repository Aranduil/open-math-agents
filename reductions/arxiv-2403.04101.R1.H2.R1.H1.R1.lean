import OMAReductions.R_arxiv_2403_04101_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_2403_04101_R1_H2_R1_H1_R1

open OMA.S_arxiv_2403_04101

def H1 : Prop :=
  ∀ n i : ℕ, n ≤ 150 → ∀ (shape : YoungDiagram),
    2 ≤ n → 1 ≤ i → i < shape.cells.card →
    2 ≤ shape.rowLen 0 → 2 ≤ shape.colLen 0 →
    IsSchurPositive
      (derivedSchur n shape i ^ 2 -
        derivedSchur n shape (i - 1) * derivedSchur n shape (i + 1))

def H2 : Prop :=
  ∀ n i : ℕ, 150 < n → n ≤ 300 → ∀ (shape : YoungDiagram),
    2 ≤ n → 1 ≤ i → i < shape.cells.card →
    2 ≤ shape.rowLen 0 → 2 ≤ shape.colLen 0 →
    IsSchurPositive
      (derivedSchur n shape i ^ 2 -
        derivedSchur n shape (i - 1) * derivedSchur n shape (i + 1))

theorem main : H1 → H2 → OMA.R_arxiv_2403_04101_R1_H2_R1.H1 := by
  intro h1 h2 n i hhi
  by_cases h : n ≤ 150
  · exact h1 n i h
  · exact h2 n i (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2403_04101_R1_H2_R1_H1_R1
