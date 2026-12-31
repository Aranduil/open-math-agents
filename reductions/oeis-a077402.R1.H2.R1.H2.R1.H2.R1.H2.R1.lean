import OMAReductions.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 3448.
-/

namespace OMA.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a077402

def H1 : Prop :=
  ∀ k : ℕ, 1724 < k → k ≤ 3448 → ¬ ((Nat.digits 3 (Nat.iterate revAdd3 k 103)).length % 2 = 0 ∧
        (Nat.iterate revAdd3 k 103) % 4 ≠ 0) →
    ¬ isPalBase3 (Nat.iterate revAdd3 k 103)

def H2 : Prop :=
  ∀ k : ℕ, 3448 < k → ¬ ((Nat.digits 3 (Nat.iterate revAdd3 k 103)).length % 2 = 0 ∧
        (Nat.iterate revAdd3 k 103) % 4 ≠ 0) →
    ¬ isPalBase3 (Nat.iterate revAdd3 k 103)

theorem main : H1 → H2 → OMA.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 3448
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a077402_R1_H2_R1_H2_R1_H2_R1_H2_R1
