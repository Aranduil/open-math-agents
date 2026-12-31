import OMAReductions.R_oeis_a254617_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1600.
-/

namespace OMA.R_oeis_a254617_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a254617

def H1 : Prop :=
  ∀ n : ℕ, 800 < n → n ≤ 1600 → Odd n →
    ∃ m : ℕ, 0 < m ∧
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1 ∧
          q.2.1 % 3 ≠ 0 ∧ q.2.2 % 3 ≠ 0 ∧
          q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card = n

def H2 : Prop :=
  ∀ n : ℕ, 1600 < n → Odd n →
    ∃ m : ℕ, 0 < m ∧
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1 ∧
          q.2.1 % 3 ≠ 0 ∧ q.2.2 % 3 ≠ 0 ∧
          q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card = n

theorem main : H1 → H2 → OMA.R_oeis_a254617_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a254617_R1_H2_R1_H2_R1_H2_R1_H2_R1
