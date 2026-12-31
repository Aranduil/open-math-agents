import OMAReductions.R_OeisA96535_conjecture_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_OeisA96535_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k N : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → (20 < k ∨ 20000 < N) → (∃ i : ℕ, OeisA96535.a i = k) → ∃ i : ℕ, N < i ∧ OeisA96535.a i = k

def H2 : Prop :=
  ∀ k N : ℕ, 300 < k → k ≤ 300 → (20 < k ∨ 20000 < N) → (∃ i : ℕ, OeisA96535.a i = k) → ∃ i : ℕ, N < i ∧ OeisA96535.a i = k

theorem main : H1 → H2 → OMA.R_OeisA96535_conjecture_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k N hlo
  by_cases h : k ≤ 300
  · exact h1 k N hlo h
  · exact h2 k N (Nat.lt_of_not_ge h)

end OMA.R_OeisA96535_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1
