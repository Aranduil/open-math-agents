import OMAReductions.R_arxiv_2608_06625_R1_H4_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_arxiv_2608_06625_R1_H4_R1_H1_R1

open OMA.S_arxiv_2608_06625

def H1 : Prop :=
  ∀ p r : ℕ, p ≤ 150 → ∀ (q s : ℤ) (K C L J : ℝ → E), 1 < p → 1 < r →
    IsCable p q K C → IsCable r s L J → ¬ KnotIsotopic L unknot →
    ¬ KnotIsotopic J unknot → RibbonConcordant J C →
    (r : ℤ) * s.sign = (p : ℤ) * q.sign

def H2 : Prop :=
  ∀ p r : ℕ, 150 < p → p ≤ 300 → ∀ (q s : ℤ) (K C L J : ℝ → E), 1 < p → 1 < r →
    IsCable p q K C → IsCable r s L J → ¬ KnotIsotopic L unknot →
    ¬ KnotIsotopic J unknot → RibbonConcordant J C →
    (r : ℤ) * s.sign = (p : ℤ) * q.sign

theorem main : H1 → H2 → OMA.R_arxiv_2608_06625_R1_H4_R1.H1 := by
  intro h1 h2 p r hhi
  by_cases h : p ≤ 150
  · exact h1 p r h
  · exact h2 p r (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2608_06625_R1_H4_R1_H1_R1
