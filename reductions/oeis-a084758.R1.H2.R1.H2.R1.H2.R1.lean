import OMAReductions.R_oeis_a084758_R1_H2_R1_H2_R1

/-!
Refine H2 at e = 1200.
-/

namespace OMA.R_oeis_a084758_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a084758

def H1 : Prop :=
  ∀ e : ℕ, 600 < e → e ≤ 1200 → Even e → ∃ N : ℕ, 1 ≤ N ∧
    ∃ s : Finset ℕ, e / 2 ≤ s.card ∧ ∀ n ∈ s, 1 ≤ n ∧
      ((n < N ∧ a (n+1) - a n < e) ∨ (N ≤ n ∧ (a n + e).Prime))

def H2 : Prop :=
  ∀ e : ℕ, 1200 < e → Even e → ∃ N : ℕ, 1 ≤ N ∧
    ∃ s : Finset ℕ, e / 2 ≤ s.card ∧ ∀ n ∈ s, 1 ≤ n ∧
      ((n < N ∧ a (n+1) - a n < e) ∨ (N ≤ n ∧ (a n + e).Prime))

theorem main : H1 → H2 → OMA.R_oeis_a084758_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 e hlo
  by_cases h : e ≤ 1200
  · exact h1 e hlo h
  · exact h2 e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a084758_R1_H2_R1_H2_R1_H2_R1
