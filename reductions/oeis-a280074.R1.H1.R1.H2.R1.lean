import OMAReductions.R_oeis_a280074_R1_H1_R1

/-!
Refine H2 at m = 7814853364204051720684.
-/

namespace OMA.R_oeis_a280074_R1_H1_R1_H2_R1

open OMA.S_oeis_a280074
open ArithmeticFunction in

def H1 : Prop :=
  ∀ m : ℕ, 3907426682102025860342 < m → m ≤ 7814853364204051720684 → m ≤ 7814853364204051720684 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

def H2 : Prop :=
  ∀ m : ℕ, 7814853364204051720684 < m → m ≤ 7814853364204051720684 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

theorem main : H1 → H2 → OMA.R_oeis_a280074_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 7814853364204051720684
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a280074_R1_H1_R1_H2_R1
