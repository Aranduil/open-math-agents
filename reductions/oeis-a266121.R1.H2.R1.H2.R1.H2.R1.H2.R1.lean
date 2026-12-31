import OMAReductions.R_oeis_a266121_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1264.
-/

namespace OMA.R_oeis_a266121_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a266121

def H1 : Prop :=
  ∀ m : ℕ, 632 < m → m ≤ 1264 → (∀ k : ℕ, 1 ≤ k → k ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = k) →
    ∃ n : ℕ, 1 ≤ n ∧ a n = m + 1

def H2 : Prop :=
  ∀ m : ℕ, 1264 < m → (∀ k : ℕ, 1 ≤ k → k ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = k) →
    ∃ n : ℕ, 1 ≤ n ∧ a n = m + 1

theorem main : H1 → H2 → OMA.R_oeis_a266121_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1264
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a266121_R1_H2_R1_H2_R1_H2_R1_H2_R1
