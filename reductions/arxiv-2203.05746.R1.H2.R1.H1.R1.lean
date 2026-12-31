import OMAReductions.R_arxiv_2203_05746_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_2203_05746_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (M : CoxeterMatrix (Fin n)),
    2 ≤ n →
    (∃ i j : Fin n, i ≠ j ∧ M i j ≠ 0) →
    (∃ i j : Fin n, i ≠ j ∧ M i j ≠ 2) →
    OMA.S_arxiv_2203_05746.AsdimLe M (OMA.S_arxiv_2203_05746.definingGraph M).cliqueNum

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (M : CoxeterMatrix (Fin n)),
    2 ≤ n →
    (∃ i j : Fin n, i ≠ j ∧ M i j ≠ 0) →
    (∃ i j : Fin n, i ≠ j ∧ M i j ≠ 2) →
    OMA.S_arxiv_2203_05746.AsdimLe M (OMA.S_arxiv_2203_05746.definingGraph M).cliqueNum

theorem main : H1 → H2 → OMA.R_arxiv_2203_05746_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2203_05746_R1_H2_R1_H1_R1
