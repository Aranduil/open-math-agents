import OMAReductions.R_oeis_a080262_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_oeis_a080262_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a080262

def H1 : Prop :=
  ∀ a b p : ℕ, a ≤ 75 → Odd a → Odd b → Nat.Coprime a b → p.Prime → 3 ≤ p →
    27 ≤ a ^ p → a ^ p + 2 ≠ b ^ 2

def H2 : Prop :=
  ∀ a b p : ℕ, 75 < a → a ≤ 150 → Odd a → Odd b → Nat.Coprime a b → p.Prime → 3 ≤ p →
    27 ≤ a ^ p → a ^ p + 2 ≠ b ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a080262_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 a b p hhi
  by_cases h : a ≤ 75
  · exact h1 a b p h
  · exact h2 a b p (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a080262_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
