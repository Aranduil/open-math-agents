import OMAReductions.R_arxiv_2609_19038_R2_H2_R1_H3_R1_H2_R1

/-!
Bisect H1 band (303, 606] at n = 454.
-/

namespace OMA.R_arxiv_2609_19038_R2_H2_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 454 → ∃ (N : ℕ) (W : Fin (2*n+1+1) → ℕ → Fin (2*n+1)), 0 < N ∧
    ∀ (a : Fin (2*n+1+1)) (b : Fin n → Fin (2*n+1+1)) (i : ℕ → Fin n) (j : ℕ → ℕ),
      (∀ r < N, j r < N ∧ a ≠ b (i r) ∧ W a r = W (b (i r)) (j r)) →
      (∀ r s, r < s → s < N → i r = i s → j r ≤ j s) → False

def H2 : Prop :=
  ∀ n : ℕ, 454 < n → n ≤ 606 → ∃ (N : ℕ) (W : Fin (2*n+1+1) → ℕ → Fin (2*n+1)), 0 < N ∧
    ∀ (a : Fin (2*n+1+1)) (b : Fin n → Fin (2*n+1+1)) (i : ℕ → Fin n) (j : ℕ → ℕ),
      (∀ r < N, j r < N ∧ a ≠ b (i r) ∧ W a r = W (b (i r)) (j r)) →
      (∀ r s, r < s → s < N → i r = i s → j r ≤ j s) → False

theorem main : H1 → H2 → OMA.R_arxiv_2609_19038_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 454
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2609_19038_R2_H2_R1_H3_R1_H2_R1_H1_R1
