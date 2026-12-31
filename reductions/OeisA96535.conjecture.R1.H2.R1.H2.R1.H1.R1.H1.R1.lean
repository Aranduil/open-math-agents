import OMAReductions.R_OeisA96535_conjecture_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_OeisA96535_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k N : ℕ, k ≤ 75 → (20 < k ∨ 20000 < N) → (∃ i : ℕ, OeisA96535.a i = k) → ∃ i : ℕ, N < i ∧ OeisA96535.a i = k

def H2 : Prop :=
  ∀ k N : ℕ, 75 < k → k ≤ 150 → (20 < k ∨ 20000 < N) → (∃ i : ℕ, OeisA96535.a i = k) → ∃ i : ℕ, N < i ∧ OeisA96535.a i = k

theorem main : H1 → H2 → OMA.R_OeisA96535_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k N hhi
  by_cases h : k ≤ 75
  · exact h1 k N h
  · exact h2 k N (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA96535_conjecture_R1_H2_R1_H2_R1_H1_R1_H1_R1
