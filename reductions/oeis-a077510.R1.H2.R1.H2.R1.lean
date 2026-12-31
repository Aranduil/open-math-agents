import OMAReductions.R_oeis_a077510_R1_H2_R1

/-!
Split tail 450 < k at k = 750.
-/

namespace OMA.R_oeis_a077510_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 450 < k → k ≤ 750 → (5 < k → ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k)

def H2 : Prop :=
  ∀ k : ℕ, 750 < k → (5 < k → ∃ q : ℕ, q.Prime ∧ k < q ∧ q ≤ k + Nat.primeCounting k)

theorem main : H1 → H2 → OMA.R_oeis_a077510_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 750
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a077510_R1_H2_R1_H2_R1
