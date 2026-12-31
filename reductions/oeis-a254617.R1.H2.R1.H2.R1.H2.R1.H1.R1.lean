import OMAReductions.R_oeis_a254617_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (400, 800] at n = 600.
-/

namespace OMA.R_oeis_a254617_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a254617

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 600 → Odd n →
    ∃ m : ℕ, 0 < m ∧
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1 ∧
          q.2.1 % 3 ≠ 0 ∧ q.2.2 % 3 ≠ 0 ∧
          q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card = n

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 800 → Odd n →
    ∃ m : ℕ, 0 < m ∧
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1 ∧
          q.2.1 % 3 ≠ 0 ∧ q.2.2 % 3 ≠ 0 ∧
          q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card = n

theorem main : H1 → H2 → OMA.R_oeis_a254617_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a254617_R1_H2_R1_H2_R1_H2_R1_H1_R1
