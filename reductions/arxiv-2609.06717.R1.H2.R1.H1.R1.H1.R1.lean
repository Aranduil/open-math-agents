import OMAReductions.R_arxiv_2609_06717_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_arxiv_2609_06717_R1_H2_R1_H1_R1_H1_R1

open OMA.S_arxiv_2609_06717

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 75 → 1 ≤ n → 2 * n + 6 < k →
    (({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t})).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
          (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)}).ncard

def H2 : Prop :=
  ∀ n k : ℕ, 75 < n → n ≤ 150 → 1 ≤ n → 2 * n + 6 < k →
    (({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t})).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
          (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)}).ncard

theorem main : H1 → H2 → OMA.R_arxiv_2609_06717_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 75
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2609_06717_R1_H2_R1_H1_R1_H1_R1
