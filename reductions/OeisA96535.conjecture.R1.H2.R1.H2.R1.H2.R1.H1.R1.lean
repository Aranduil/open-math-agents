import OMAReductions.R_OeisA96535_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_OeisA96535_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k N : ℕ, 300 < k → k ≤ 450 → (20 < k ∨ 20000 < N) → (∃ i : ℕ, OeisA96535.a i = k) → ∃ i : ℕ, N < i ∧ OeisA96535.a i = k

def H2 : Prop :=
  ∀ k N : ℕ, 450 < k → k ≤ 600 → (20 < k ∨ 20000 < N) → (∃ i : ℕ, OeisA96535.a i = k) → ∃ i : ℕ, N < i ∧ OeisA96535.a i = k

theorem main : H1 → H2 → OMA.R_OeisA96535_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k N hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k N hlo h
  · exact h2 k N (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA96535_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
