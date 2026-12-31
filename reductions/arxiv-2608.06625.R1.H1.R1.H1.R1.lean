import OMAReductions.R_arxiv_2608_06625_R1_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_arxiv_2608_06625_R1_H1_R1_H1_R1

open OMA.S_arxiv_2608_06625

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 150 → ∀ (q : ℤ) (K C J : ℝ → E), 1 < p → IsCable p q K C →
    ¬ KnotIsotopic J unknot → RibbonConcordant J C →
    ∃ (L : ℝ → E) (r : ℕ) (s : ℤ), 1 < r ∧ IsCable r s L J

def H2 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → ∀ (q : ℤ) (K C J : ℝ → E), 1 < p → IsCable p q K C →
    ¬ KnotIsotopic J unknot → RibbonConcordant J C →
    ∃ (L : ℝ → E) (r : ℕ) (s : ℤ), 1 < r ∧ IsCable r s L J

theorem main : H1 → H2 → OMA.R_arxiv_2608_06625_R1_H1_R1.H1 := by
  intro h1 h2 p hhi
  by_cases h : p ≤ 150
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2608_06625_R1_H1_R1_H1_R1
