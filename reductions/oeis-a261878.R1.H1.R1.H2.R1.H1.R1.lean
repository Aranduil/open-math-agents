import OMAReductions.R_oeis_a261878_R1_H1_R1_H2_R1

/-!
Bisect H1 at a = 150.
-/

namespace OMA.R_oeis_a261878_R1_H1_R1_H2_R1_H1_R1

open scoped BigOperators
open OMA.S_oeis_a261878 (H)

def H1 : Prop :=
  ∀ a b c d : ℕ, a ≤ 150 → 2 ≤ a → a ≤ b → 7 < b → b + 1 < c → c ≤ d →
    Int.fract (-OMA.S_oeis_a261878.H a b) ≠ Int.fract (OMA.S_oeis_a261878.H c d)

def H2 : Prop :=
  ∀ a b c d : ℕ, 150 < a → a ≤ 300 → 2 ≤ a → a ≤ b → 7 < b → b + 1 < c → c ≤ d →
    Int.fract (-OMA.S_oeis_a261878.H a b) ≠ Int.fract (OMA.S_oeis_a261878.H c d)

theorem main : H1 → H2 → OMA.R_oeis_a261878_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a b c d hhi
  by_cases h : a ≤ 150
  · exact h1 a b c d h
  · exact h2 a b c d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a261878_R1_H1_R1_H2_R1_H1_R1
