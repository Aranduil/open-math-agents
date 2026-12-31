import OMAReductions.R_arxiv_2609_19038_R2_H4_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_2609_19038_R2_H4_R1_H1_R1

open OMA.S_arxiv_2609_19038 Filter

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 0 < n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      ∃ (A : Set X) (d : X → Fin (2*n+1)), A ∈ residual X ∧
        (∀ x ∈ A, ∀ i, F i x ∈ A) ∧
        (∀ x ∈ A, ∀ i, x ≠ F i x → d x ≠ d (F i x)) ∧
        ∀ a, BaireMeasurableSet {x | d x = a}

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 0 < n →
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (F : Fin n → X → X), (∀ i, Measurable (F i)) →
      ∃ (A : Set X) (d : X → Fin (2*n+1)), A ∈ residual X ∧
        (∀ x ∈ A, ∀ i, F i x ∈ A) ∧
        (∀ x ∈ A, ∀ i, x ≠ F i x → d x ≠ d (F i x)) ∧
        ∀ a, BaireMeasurableSet {x | d x = a}

theorem main : H1 → H2 → OMA.R_arxiv_2609_19038_R2_H4_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2609_19038_R2_H4_R1_H1_R1
