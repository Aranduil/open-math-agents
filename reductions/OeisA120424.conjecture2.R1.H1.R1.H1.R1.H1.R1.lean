import OMAReductions.R_OeisA120424_conjecture2_R1_H1_R1_H1_R1

/-!
Bisect H1 at M = 75.
-/

namespace OMA.R_OeisA120424_conjecture2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ M : ℕ, M ≤ 75 → M ≤ 14 → ∃ n : ℕ, M < n ∧ n ≤ 14 ∧
    (OeisA120424.a (n + 1) = OeisA120424.a n + 1 ∨ OeisA120424.a n = OeisA120424.a (n + 1) + 1)

def H2 : Prop :=
  ∀ M : ℕ, 75 < M → M ≤ 150 → M ≤ 14 → ∃ n : ℕ, M < n ∧ n ≤ 14 ∧
    (OeisA120424.a (n + 1) = OeisA120424.a n + 1 ∨ OeisA120424.a n = OeisA120424.a (n + 1) + 1)

theorem main : H1 → H2 → OMA.R_OeisA120424_conjecture2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 M hhi
  by_cases h : M ≤ 75
  · exact h1 M h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA120424_conjecture2_R1_H1_R1_H1_R1_H1_R1
