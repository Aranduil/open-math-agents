import OMAReductions.R_arxiv_2207_02509_R1_H3_R1_H2_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_arxiv_2207_02509_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → p.Prime → p % 8 = 1 →
    (∃ q y : ℚ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ y ^ 2 = 2 * (p : ℚ) * (q ^ 4 + 1)) →
      ∃ t z : ℚ, t ≠ 0 ∧ z ≠ 0 ∧
        z ^ 2 = (p : ℚ) * ((t ^ 2 - 2 * t - 1) * (t ^ 2 + 2 * t - 1))

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p.Prime → p % 8 = 1 →
    (∃ q y : ℚ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ y ^ 2 = 2 * (p : ℚ) * (q ^ 4 + 1)) →
      ∃ t z : ℚ, t ≠ 0 ∧ z ≠ 0 ∧
        z ^ 2 = (p : ℚ) * ((t ^ 2 - 2 * t - 1) * (t ^ 2 + 2 * t - 1))

theorem main : H1 → H2 → OMA.R_arxiv_2207_02509_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2207_02509_R1_H3_R1_H2_R1_H1_R1
