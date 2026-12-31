import OMAReductions.R_oeis_a247342_R1_H2_R1

/-!
Refine H2 at n = 800.
-/

namespace OMA.R_oeis_a247342_R1_H2_R1_H2_R1

open OMA.S_oeis_a247342

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 800 → ∃ k : ℕ, 1 ≤ k ∧
      ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
        2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 800 < n → ∃ k : ℕ, 1 ≤ k ∧
      ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
        2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a247342_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 800
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a247342_R1_H2_R1_H2_R1
