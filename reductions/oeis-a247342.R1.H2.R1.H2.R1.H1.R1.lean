import OMAReductions.R_oeis_a247342_R1_H2_R1_H2_R1

/-!
Bisect H1 band (400, 800] at n = 600.
-/

namespace OMA.R_oeis_a247342_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a247342

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 600 → ∃ k : ℕ, 1 ≤ k ∧
      ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
        2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 800 → ∃ k : ℕ, 1 ≤ k ∧
      ((10 ^ k - 1) / 3 * 5 ^ (Nat.digits 10 (2 ^ n)).length +
        2 ^ (n - (Nat.digits 10 (2 ^ n)).length)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a247342_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a247342_R1_H2_R1_H2_R1_H1_R1
