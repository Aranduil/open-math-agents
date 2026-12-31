import OMAReductions.R_oeis_a237594_R1_H2_R1

/-!
Bisect H1 band (1000, 2000] at p = 1500.
-/

namespace OMA.R_oeis_a237594_R1_H2_R1_H1_R1

open OMA.S_oeis_a237594

def H1 : Prop :=
  ∀ p : ℕ, 1000 < p → p ≤ 1500 → Nat.Prime p →
    ¬ IsPrimitiveRootMod 2 p →
    ¬ IsPrimitiveRootMod 5 p →
    ¬ IsPrimitiveRootMod 52 p →
    ¬ IsPrimitiveRootMod 877 p →
    ∃ q : ℕ, Nat.Prime q ∧ 2 * q < p ∧ IsPrimitiveRootMod (Nat.bell q) p

def H2 : Prop :=
  ∀ p : ℕ, 1500 < p → p ≤ 2000 → Nat.Prime p →
    ¬ IsPrimitiveRootMod 2 p →
    ¬ IsPrimitiveRootMod 5 p →
    ¬ IsPrimitiveRootMod 52 p →
    ¬ IsPrimitiveRootMod 877 p →
    ∃ q : ℕ, Nat.Prime q ∧ 2 * q < p ∧ IsPrimitiveRootMod (Nat.bell q) p

theorem main : H1 → H2 → OMA.R_oeis_a237594_R1_H2_R1.H1 := by
  intro h1 h2 p hlo hhi
  by_cases h : p ≤ 1500
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a237594_R1_H2_R1_H1_R1
