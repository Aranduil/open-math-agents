import OMAReductions.R_oeis_a177768_R1_H2_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_oeis_a177768_R1_H2_R1_H2_R1

open OMA.S_oeis_a177768

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 2

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∃ p : ℕ, p.Prime ∧ (Nat.digits 2 p).sum = 2 ^ k - 2

theorem main : H1 → H2 → OMA.R_oeis_a177768_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a177768_R1_H2_R1_H2_R1
