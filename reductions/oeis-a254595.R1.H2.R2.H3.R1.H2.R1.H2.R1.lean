import OMAReductions.R_oeis_a254595_R1_H2_R2_H3_R1_H2_R1

/-!
Refine H2 at n = 1600.
-/

namespace OMA.R_oeis_a254595_R1_H2_R2_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a254595

def H1 : Prop :=
  ∀ n : ℕ, 800 < n → n ≤ 1600 → ∃ m : ℕ, 0 < m ∧ m % 13 = 10 ∧ m % 169 ≠ 49 ∧
      {t : ℕ × ℕ × ℕ |
        t.1 % 2 = 1 ∧ t.2.1 % 6 = 1 ∧ t.2.2 % 6 = 5 ∧
        6 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 24 * m + 8}.ncard = n

def H2 : Prop :=
  ∀ n : ℕ, 1600 < n → ∃ m : ℕ, 0 < m ∧ m % 13 = 10 ∧ m % 169 ≠ 49 ∧
      {t : ℕ × ℕ × ℕ |
        t.1 % 2 = 1 ∧ t.2.1 % 6 = 1 ∧ t.2.2 % 6 = 5 ∧
        6 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 24 * m + 8}.ncard = n

theorem main : H1 → H2 → OMA.R_oeis_a254595_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a254595_R1_H2_R2_H3_R1_H2_R1_H2_R1
