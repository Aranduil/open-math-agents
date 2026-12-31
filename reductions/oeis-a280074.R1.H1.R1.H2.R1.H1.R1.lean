import OMAReductions.R_oeis_a280074_R1_H1_R1_H2_R1

/-!
Bisect H1 band (3907426682102025860342, 7814853364204051720684] at m = 5861140023153038790513.
-/

namespace OMA.R_oeis_a280074_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a280074
open ArithmeticFunction in

def H1 : Prop :=
  ∀ m : ℕ, 3907426682102025860342 < m → m ≤ 5861140023153038790513 → m ≤ 7814853364204051720684 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

def H2 : Prop :=
  ∀ m : ℕ, 5861140023153038790513 < m → m ≤ 7814853364204051720684 → m ≤ 7814853364204051720684 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

theorem main : H1 → H2 → OMA.R_oeis_a280074_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 5861140023153038790513
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a280074_R1_H1_R1_H2_R1_H1_R1
