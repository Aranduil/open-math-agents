import OMAReductions.R_arxiv_2609_19038_R1_H3_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_2609_19038_R1_H3_R1_H1_R1

open OMA.S_arxiv_2609_19038

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 0 < n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      ¬ (∃ k, OMA.S_arxiv_2609_19038.admitsBorelColoring
        (OMA.S_arxiv_2609_19038.generatedGraph F) k) →
      ∃ c : (OMA.S_arxiv_2609_19038.generatedGraph F).Coloring (Fin (2 * n + 1)),
        ∀ a, BaireMeasurableSet {x | c x = a}

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 0 < n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      ¬ (∃ k, OMA.S_arxiv_2609_19038.admitsBorelColoring
        (OMA.S_arxiv_2609_19038.generatedGraph F) k) →
      ∃ c : (OMA.S_arxiv_2609_19038.generatedGraph F).Coloring (Fin (2 * n + 1)),
        ∀ a, BaireMeasurableSet {x | c x = a}

theorem main : H1 → H2 → OMA.R_arxiv_2609_19038_R1_H3_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2609_19038_R1_H3_R1_H1_R1
