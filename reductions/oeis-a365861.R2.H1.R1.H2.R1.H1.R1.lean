import OMAReductions.R_oeis_a365861_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at x = 450.
-/

namespace OMA.R_oeis_a365861_R2_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a365861

def H1 : Prop :=
  ∀ x : ℕ, 300 < x → x ≤ 450 → IsSemi x →
    {k : ℕ | IsSemi k ∧ k % 2 ≠ x % 2 ∧
      IsSemi (Nat.dist k x) ∧ IsSemi (k + x)}.Infinite

def H2 : Prop :=
  ∀ x : ℕ, 450 < x → x ≤ 600 → IsSemi x →
    {k : ℕ | IsSemi k ∧ k % 2 ≠ x % 2 ∧
      IsSemi (Nat.dist k x) ∧ IsSemi (k + x)}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a365861_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 x hlo hhi
  by_cases h : x ≤ 450
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a365861_R2_H1_R1_H2_R1_H1_R1
