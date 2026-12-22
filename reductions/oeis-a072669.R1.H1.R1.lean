import OMAReductions.R_oeis_a072669_R1

namespace OMA.R_oeis_a072669_R1_H1_R1

def H1 : Prop :=
  (∀ N : ℕ, 100361 ≤ N → ∃ n : ℕ, N < n ∧ n.Prime ∧ (n + 2).Prime ∧ (2 * n + 1).Prime) →
  {n : ℕ | n.Prime ∧ (n + 2).Prime ∧ (2 * n + 1).Prime}.Infinite

def H2 : Prop :=
  ∀ N : ℕ, 100361 ≤ N → ∃ n : ℕ, N < n ∧ n.Prime ∧ (n + 2).Prime ∧ (2 * n + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a072669_R1.H1 := by
  intro h1 h2
  exact h1 h2

end OMA.R_oeis_a072669_R1_H1_R1
