import OMAReductions.R_oeis_a235712_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at q = 1200.
-/

namespace OMA.R_oeis_a235712_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 600 < q → q ≤ 1200 → q.Prime → 7 ≤ q → q % 5 = 4 →
    ¬ IsSquare (2 : ZMod q) → IsSquare (33 : ZMod q) →
    IsSquare (129 : ZMod q) → ¬ (q - 6).Prime →
    ∃ a : ℕ, Odd a ∧ a ≤ q / 2 ∧
      ((a.Prime ∧ jacobiSym (2 ^ a + 1) q = -1) ∨
        ((q - 1 - a).Prime ∧ jacobiSym (2 ^ a + 1) q = 1))

def H2 : Prop :=
  ∀ q : ℕ, 1200 < q → q.Prime → 7 ≤ q → q % 5 = 4 →
    ¬ IsSquare (2 : ZMod q) → IsSquare (33 : ZMod q) →
    IsSquare (129 : ZMod q) → ¬ (q - 6).Prime →
    ∃ a : ℕ, Odd a ∧ a ≤ q / 2 ∧
      ((a.Prime ∧ jacobiSym (2 ^ a + 1) q = -1) ∨
        ((q - 1 - a).Prime ∧ jacobiSym (2 ^ a + 1) q = 1))

theorem main : H1 → H2 → OMA.R_oeis_a235712_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 1200
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a235712_R1_H2_R1_H1_R1_H2_R1_H2_R1
