import OMAReductions.R_oeis_a217499_R1_H3_R1_H2_R1

/-!
Bisect H1 band (300, 600] at m = 450.
-/

namespace OMA.R_oeis_a217499_R1_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a217499

def H1 : Prop :=
  ∀ m p : ℕ, 300 < m → m ≤ 450 → 1 ≤ m → p = f (3 * m + 2) → p.Prime →
    ¬ ((6 * p + 1).Prime ∧ ∃ x : ZMod (6 * p + 1), x ^ 3 = 2) →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) ≠
    (2 : ZMod (2 ^ p - 1)) ^ (9 * m ^ 2 + 117 * m + 91)

def H2 : Prop :=
  ∀ m p : ℕ, 450 < m → m ≤ 600 → 1 ≤ m → p = f (3 * m + 2) → p.Prime →
    ¬ ((6 * p + 1).Prime ∧ ∃ x : ZMod (6 * p + 1), x ^ 3 = 2) →
    Nat.iterate (fun x : ZMod (2 ^ p - 1) => x ^ 2 - 2) (p - 3)
      (((2 ^ p + 1) / 3 : ℕ) : ZMod (2 ^ p - 1)) ≠
    (2 : ZMod (2 ^ p - 1)) ^ (9 * m ^ 2 + 117 * m + 91)

theorem main : H1 → H2 → OMA.R_oeis_a217499_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 m p hlo hhi
  by_cases h : m ≤ 450
  · exact h1 m p hlo h
  · exact h2 m p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a217499_R1_H3_R1_H2_R1_H1_R1
