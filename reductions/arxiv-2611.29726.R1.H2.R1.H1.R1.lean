import OMAReductions.R_arxiv_2611_29726_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_2611_29726_R1_H2_R1_H1_R1

open SimpleGraph
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin n)),
    G.Connected →
    (∀ v, Even (OMA.S_arxiv_2611_29726.degree G v)) →
    (∃ v, 6 ≤ OMA.S_arxiv_2611_29726.degree G v) →
      (OMA.S_arxiv_2611_29726.orientationCount G : ℝ) ≤
        ∏ v : Fin n, (OMA.S_arxiv_2611_29726.orientationCount
          (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G v + 1))) : ℝ) ^
            (1 / ((OMA.S_arxiv_2611_29726.degree G v : ℝ) + 1))

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)),
    G.Connected →
    (∀ v, Even (OMA.S_arxiv_2611_29726.degree G v)) →
    (∃ v, 6 ≤ OMA.S_arxiv_2611_29726.degree G v) →
      (OMA.S_arxiv_2611_29726.orientationCount G : ℝ) ≤
        ∏ v : Fin n, (OMA.S_arxiv_2611_29726.orientationCount
          (⊤ : SimpleGraph (Fin (OMA.S_arxiv_2611_29726.degree G v + 1))) : ℝ) ^
            (1 / ((OMA.S_arxiv_2611_29726.degree G v : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_arxiv_2611_29726_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2611_29726_R1_H2_R1_H1_R1
