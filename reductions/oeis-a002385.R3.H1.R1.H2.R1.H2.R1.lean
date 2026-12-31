import OMAReductions.R_oeis_a002385_R3_H1_R1_H2_R1

/-!
Refine H2 at p = 1600.
-/

namespace OMA.R_oeis_a002385_R3_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a002385

def H1 : Prop :=
  ∀ p : ℕ, 800 < p → p ≤ 1600 → (Nat.digits 10 p).length < 1500 →
    (Nat.digits 10 p).length ≤ (Nat.digits 10 p.primeCounting).length + 2 →
    ¬ (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting)

def H2 : Prop :=
  ∀ p : ℕ, 1600 < p → (Nat.digits 10 p).length < 1500 →
    (Nat.digits 10 p).length ≤ (Nat.digits 10 p.primeCounting).length + 2 →
    ¬ (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting)

theorem main : H1 → H2 → OMA.R_oeis_a002385_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002385_R3_H1_R1_H2_R1_H2_R1
