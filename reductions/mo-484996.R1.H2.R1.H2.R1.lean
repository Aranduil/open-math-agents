import OMAReductions.R_mo_484996_R1_H2_R1

/-!
Refine H2 at b = 606.
-/

namespace OMA.R_mo_484996_R1_H2_R1_H2_R1

open OMA.S_mo_484996 (digit)
open LiouvilleNumber
open scoped BigOperators

def H1 : Prop :=
  ∀ b : ℕ, 303 < b → b ≤ 606 → (∀ k : ℕ, 0 < k → b ≠ 3 ^ k) →
    {d : ℤ | {n : ℕ | digit (liouvilleNumber 3) b n = d}.Infinite}.ncard ≤ 2

def H2 : Prop :=
  ∀ b : ℕ, 606 < b → (∀ k : ℕ, 0 < k → b ≠ 3 ^ k) →
    {d : ℤ | {n : ℕ | digit (liouvilleNumber 3) b n = d}.Infinite}.ncard ≤ 2

theorem main : H1 → H2 → OMA.R_mo_484996_R1_H2_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 606
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_mo_484996_R1_H2_R1_H2_R1
