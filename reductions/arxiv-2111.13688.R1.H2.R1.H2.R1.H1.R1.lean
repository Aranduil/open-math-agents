import OMAReductions.R_arxiv_2111_13688_R1_H2_R1_H2_R1

/-!
Bisect H1 band (303, 606] at d = 454.
-/

namespace OMA.R_arxiv_2111_13688_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, 303 < d → d ≤ 454 → ∃ N : ℕ, 1 ≤ N ∧ ∀ w : Fin (d + 1) → ℝ, (∀ i, 0 < w i) →
      ∃ t : ℝ, 0 ≤ t ∧ (∃ i, t * w i ≤ (N : ℝ)) ∧
        ∀ i, (1 : ℝ) / ((d : ℝ) + 2) ≤ Int.fract (t * w i) ∧
          Int.fract (t * w i) ≤ 1 - 1 / ((d : ℝ) + 2)

def H2 : Prop :=
  ∀ d : ℕ, 454 < d → d ≤ 606 → ∃ N : ℕ, 1 ≤ N ∧ ∀ w : Fin (d + 1) → ℝ, (∀ i, 0 < w i) →
      ∃ t : ℝ, 0 ≤ t ∧ (∃ i, t * w i ≤ (N : ℝ)) ∧
        ∀ i, (1 : ℝ) / ((d : ℝ) + 2) ≤ Int.fract (t * w i) ∧
          Int.fract (t * w i) ≤ 1 - 1 / ((d : ℝ) + 2)

theorem main : H1 → H2 → OMA.R_arxiv_2111_13688_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 454
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2111_13688_R1_H2_R1_H2_R1_H1_R1
