import OMAReductions.R_oeis_a007504_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a007504_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a007504 (a IsPractical)
open scoped Pointwise

def H1 : Prop :=
  ∀ m r : ℕ, 600 < m → m ≤ 1200 → 0 < m → 0 < r → r < Nat.nth Nat.Prime m → 16866 < a m + r →
    ¬ r.Prime → a m + r - 2 ∉ a '' Set.Ico 1 m →
    ∃ k ∈ Set.Ico 1 m, (a m + r + k) % 2 = 0 ∧ (a m + r - a k).Prime

def H2 : Prop :=
  ∀ m r : ℕ, 1200 < m → 0 < m → 0 < r → r < Nat.nth Nat.Prime m → 16866 < a m + r →
    ¬ r.Prime → a m + r - 2 ∉ a '' Set.Ico 1 m →
    ∃ k ∈ Set.Ico 1 m, (a m + r + k) % 2 = 0 ∧ (a m + r - a k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a007504_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m r hlo
  by_cases h : m ≤ 1200
  · exact h1 m r hlo h
  · exact h2 m r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007504_R1_H2_R1_H2_R1_H2_R1
