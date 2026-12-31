import OMAReductions.R_oeis_a217499_R1_H3_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a217499_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a217499

def H1 : Prop :=
  ∀ m p : ℕ, 600 < m → m ≤ 1200 → 1 ≤ m → p = f (3 * m + 2) → p.Prime →
    ¬ ((6 * p + 1).Prime ∧ ∃ x : ZMod (6 * p + 1), x ^ 3 = 2) →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) ≠
    (2 : ZMod (2 ^ p - 1)) ^ (9 * m ^ 2 + 117 * m + 91)

def H2 : Prop :=
  ∀ m p : ℕ, 1200 < m → 1 ≤ m → p = f (3 * m + 2) → p.Prime →
    ¬ ((6 * p + 1).Prime ∧ ∃ x : ZMod (6 * p + 1), x ^ 3 = 2) →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) ≠
    (2 : ZMod (2 ^ p - 1)) ^ (9 * m ^ 2 + 117 * m + 91)

theorem main : H1 → H2 → OMA.R_oeis_a217499_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m p hlo
  by_cases h : m ≤ 1200
  · exact h1 m p hlo h
  · exact h2 m p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a217499_R1_H3_R1_H2_R1_H2_R1
