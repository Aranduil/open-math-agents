import OMAReductions.R_oeis_a190638_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_oeis_a190638_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a190638
open OMA.R_oeis_a190638_R1 (key)
open OMA.R_oeis_a190638_R1_H1_R1 (second_base_pow_eq_neg_one)

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → ¬ 3 ∣ m → m.primeFactors.card = 2 → ¬ Squarefree m →
    Odd m → m % 4 = 3 → m % 5 ≠ 1 → m % 7 ≠ 6 →
    (∀ r : ℕ, r.Prime → r ∣ 6 * m - 1 → r % 8 = 1 ∨ r % 8 = 3) →
    (2 : ZMod (6 * m - 1)) ^ (3 * m * (6 * m - 1)) = -1 →
    ¬ isTerm (3 * m)

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → ¬ 3 ∣ m → m.primeFactors.card = 2 → ¬ Squarefree m →
    Odd m → m % 4 = 3 → m % 5 ≠ 1 → m % 7 ≠ 6 →
    (∀ r : ℕ, r.Prime → r ∣ 6 * m - 1 → r % 8 = 1 ∨ r % 8 = 3) →
    (2 : ZMod (6 * m - 1)) ^ (3 * m * (6 * m - 1)) = -1 →
    ¬ isTerm (3 * m)

theorem main : H1 → H2 → OMA.R_oeis_a190638_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a190638_R1_H1_R1_H1_R1_H2_R1_H2_R1
