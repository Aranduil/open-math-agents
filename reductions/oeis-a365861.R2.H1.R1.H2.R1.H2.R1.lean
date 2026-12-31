import OMAReductions.R_oeis_a365861_R2_H1_R1_H2_R1

/-!
Refine H2 at x = 1200.
-/

namespace OMA.R_oeis_a365861_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a365861

def H1 : Prop :=
  ∀ x : ℕ, 600 < x → x ≤ 1200 → IsSemi x →
    {k : ℕ | IsSemi k ∧ k % 2 ≠ x % 2 ∧
      IsSemi (Nat.dist k x) ∧ IsSemi (k + x)}.Infinite

def H2 : Prop :=
  ∀ x : ℕ, 1200 < x → IsSemi x →
    {k : ℕ | IsSemi k ∧ k % 2 ≠ x % 2 ∧
      IsSemi (Nat.dist k x) ∧ IsSemi (k + x)}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a365861_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 1200
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_oeis_a365861_R2_H1_R1_H2_R1_H2_R1
