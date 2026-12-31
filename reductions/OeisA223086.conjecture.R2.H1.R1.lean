import OMAReductions.R_OeisA223086_conjecture_R2

/-!
Split H1 at N = 300.
-/

namespace OMA.R_OeisA223086_conjecture_R2_H1_R1

open OeisA223086 Function Finset

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ n : ℕ, N ≤ n ∧
    7 * n ≤ 30 * ∑ i ∈ range n, (if (step^[i] 64) % 4 = 0 then 1 else 0)

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ n : ℕ, N ≤ n ∧
    7 * n ≤ 30 * ∑ i ∈ range n, (if (step^[i] 64) % 4 = 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_OeisA223086_conjecture_R2.H1 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_OeisA223086_conjecture_R2_H1_R1
