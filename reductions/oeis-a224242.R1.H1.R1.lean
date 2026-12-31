import OMAReductions.R_oeis_a224242_R1

/-!
Split H1 at N = 300.
-/

namespace OMA.R_oeis_a224242_R1_H1_R1

open OMA.S_oeis_a224242

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → Even N → ∃ k ≥ N, P k ∧ ∀ n : ℕ, k ≠ 2 ^ (n + 2) * (2 ^ (n + 1) - 1)

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → Even N → ∃ k ≥ N, P k ∧ ∀ n : ℕ, k ≠ 2 ^ (n + 2) * (2 ^ (n + 1) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a224242_R1.H1 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_oeis_a224242_R1_H1_R1
