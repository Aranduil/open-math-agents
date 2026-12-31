import OMAReductions.R_arxiv_2609_19038_R2_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 1212.
-/

namespace OMA.R_arxiv_2609_19038_R2_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 606 < n → n ≤ 1212 → ∃ (N : ℕ) (W : Fin (2*n+1+1) → ℕ → Fin (2*n+1)), 0 < N ∧
    ∀ (a : Fin (2*n+1+1)) (b : Fin n → Fin (2*n+1+1)) (i : ℕ → Fin n) (j : ℕ → ℕ),
      (∀ r < N, j r < N ∧ a ≠ b (i r) ∧ W a r = W (b (i r)) (j r)) →
      (∀ r s, r < s → s < N → i r = i s → j r ≤ j s) → False

def H2 : Prop :=
  ∀ n : ℕ, 1212 < n → ∃ (N : ℕ) (W : Fin (2*n+1+1) → ℕ → Fin (2*n+1)), 0 < N ∧
    ∀ (a : Fin (2*n+1+1)) (b : Fin n → Fin (2*n+1+1)) (i : ℕ → Fin n) (j : ℕ → ℕ),
      (∀ r < N, j r < N ∧ a ≠ b (i r) ∧ W a r = W (b (i r)) (j r)) →
      (∀ r s, r < s → s < N → i r = i s → j r ≤ j s) → False

theorem main : H1 → H2 → OMA.R_arxiv_2609_19038_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1212
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2609_19038_R2_H2_R1_H3_R1_H2_R1_H2_R1
