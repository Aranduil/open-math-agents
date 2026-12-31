import OMAReductions.R_oeis_a341037_R1_H1_R1_H2_R1

/-!
Refine H2 at s = 1204.
-/

namespace OMA.R_oeis_a341037_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a341037

def H1 : Prop :=
  ∀ s : ℕ, 602 < s → s ≤ 1204 → (∀ z : ℕ, 1 ≤ z → z*(10^(Nat.digits 10 z).length-3) ≠ s) →
    ∃ j n : ℕ, 1 ≤ n ∧ a n=((fun y : ℕ => y*(10^(Nat.digits 10 y).length-3))^[j]) s

def H2 : Prop :=
  ∀ s : ℕ, 1204 < s → (∀ z : ℕ, 1 ≤ z → z*(10^(Nat.digits 10 z).length-3) ≠ s) →
    ∃ j n : ℕ, 1 ≤ n ∧ a n=((fun y : ℕ => y*(10^(Nat.digits 10 y).length-3))^[j]) s

theorem main : H1 → H2 → OMA.R_oeis_a341037_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 s hlo
  by_cases h : s ≤ 1204
  · exact h1 s hlo h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a341037_R1_H1_R1_H2_R1_H2_R1
