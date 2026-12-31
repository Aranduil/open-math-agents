import OMAReductions.R_oeis_a365861_R2_H1_R1

/-!
Bisect H1 at x = 150.
-/

namespace OMA.R_oeis_a365861_R2_H1_R1_H1_R1

open OMA.S_oeis_a365861

def H1 : Prop :=
  ∀ x : ℕ, x ≤ 150 → IsSemi x →
    {k : ℕ | IsSemi k ∧ k % 2 ≠ x % 2 ∧
      IsSemi (Nat.dist k x) ∧ IsSemi (k + x)}.Infinite

def H2 : Prop :=
  ∀ x : ℕ, 150 < x → x ≤ 300 → IsSemi x →
    {k : ℕ | IsSemi k ∧ k % 2 ≠ x % 2 ∧
      IsSemi (Nat.dist k x) ∧ IsSemi (k + x)}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a365861_R2_H1_R1.H1 := by
  intro h1 h2 x hhi
  by_cases h : x ≤ 150
  · exact h1 x h
  · exact h2 x (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a365861_R2_H1_R1_H1_R1
