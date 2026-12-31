import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1

/-!
Bisect H1 at j = 150.
-/

namespace OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 150 → j ≠ 0 → j ≠ 2 → ∃ n : ℕ,
    j / 3^n % 3 = ((2*4^(j % 3^n)-1) / 3^(n+1) + 1) % 3

def H2 : Prop :=
  ∀ j : ℕ, 150 < j → j ≤ 300 → j ≠ 0 → j ≠ 2 → ∃ n : ℕ,
    j / 3^n % 3 = ((2*4^(j % 3^n)-1) / 3^(n+1) + 1) % 3

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 j hhi
  by_cases h : j ≤ 150
  · exact h1 j h
  · exact h2 j (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1_H1_R1
