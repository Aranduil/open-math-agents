import OMAReductions.R_oeis_a238645_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1360.
-/

namespace OMA.R_oeis_a238645_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a238645

def H1 : Prop :=
  ∀ n : ℕ, 680 < n → n ≤ 1360 → Odd n → n ∉ ({43, 51, 63, 81, 115} : Finset ℕ) →
    ∃ p : ℕ, p < 2 * n ∧ p % 4 = 1 ∧ p.Prime ∧ (Q ((p - 1) / 2 * n)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1360 < n → Odd n → n ∉ ({43, 51, 63, 81, 115} : Finset ℕ) →
    ∃ p : ℕ, p < 2 * n ∧ p % 4 = 1 ∧ p.Prime ∧ (Q ((p - 1) / 2 * n)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a238645_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1360
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a238645_R1_H2_R1_H2_R1_H2_R1_H2_R1
