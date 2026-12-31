import OMAReductions.R_oeis_a264010_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1228.
-/

namespace OMA.R_oeis_a264010_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a264010

def H1 : Prop :=
  ∀ n : ℕ, 614 < n → n ≤ 1228 → ∃ x y z : ℕ, PP y ∧ PP z ∧
          x * (x + 1) + y * (y + 1) / 2 + 3 * (z * (z + 1) / 2) = n

def H2 : Prop :=
  ∀ n : ℕ, 1228 < n → ∃ x y z : ℕ, PP y ∧ PP z ∧
          x * (x + 1) + y * (y + 1) / 2 + 3 * (z * (z + 1) / 2) = n

theorem main : H1 → H2 → OMA.R_oeis_a264010_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1228
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a264010_R1_H4_R1_H2_R1_H2_R1
