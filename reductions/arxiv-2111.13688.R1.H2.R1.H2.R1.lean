import OMAReductions.R_arxiv_2111_13688_R1_H2_R1

/-!
Refine H2 at d = 606.
-/

namespace OMA.R_arxiv_2111_13688_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 303 < d → d ≤ 606 → ∃ N : ℕ, 1 ≤ N ∧ ∀ w : Fin (d + 1) → ℝ, (∀ i, 0 < w i) →
      ∃ t : ℝ, 0 ≤ t ∧ (∃ i, t * w i ≤ (N : ℝ)) ∧
        ∀ i, (1 : ℝ) / ((d : ℝ) + 2) ≤ Int.fract (t * w i) ∧
          Int.fract (t * w i) ≤ 1 - 1 / ((d : ℝ) + 2)

def H2 : Prop :=
  ∀ d : ℕ, 606 < d → ∃ N : ℕ, 1 ≤ N ∧ ∀ w : Fin (d + 1) → ℝ, (∀ i, 0 < w i) →
      ∃ t : ℝ, 0 ≤ t ∧ (∃ i, t * w i ≤ (N : ℝ)) ∧
        ∀ i, (1 : ℝ) / ((d : ℝ) + 2) ≤ Int.fract (t * w i) ∧
          Int.fract (t * w i) ≤ 1 - 1 / ((d : ℝ) + 2)

theorem main : H1 → H2 → OMA.R_arxiv_2111_13688_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 606
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2111_13688_R1_H2_R1_H2_R1
