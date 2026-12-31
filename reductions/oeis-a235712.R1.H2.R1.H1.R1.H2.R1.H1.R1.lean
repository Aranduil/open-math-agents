import OMAReductions.R_oeis_a235712_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at q = 450.
-/

namespace OMA.R_oeis_a235712_R1_H2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, 300 < q → q ≤ 450 → q.Prime → 7 ≤ q → q % 5 = 4 →
    ¬ IsSquare (2 : ZMod q) → IsSquare (33 : ZMod q) →
    IsSquare (129 : ZMod q) → ¬ (q - 6).Prime →
    ∃ a : ℕ, Odd a ∧ a ≤ q / 2 ∧
      ((a.Prime ∧ jacobiSym (2 ^ a + 1) q = -1) ∨
        ((q - 1 - a).Prime ∧ jacobiSym (2 ^ a + 1) q = 1))

def H2 : Prop :=
  ∀ q : ℕ, 450 < q → q ≤ 600 → q.Prime → 7 ≤ q → q % 5 = 4 →
    ¬ IsSquare (2 : ZMod q) → IsSquare (33 : ZMod q) →
    IsSquare (129 : ZMod q) → ¬ (q - 6).Prime →
    ∃ a : ℕ, Odd a ∧ a ≤ q / 2 ∧
      ((a.Prime ∧ jacobiSym (2 ^ a + 1) q = -1) ∨
        ((q - 1 - a).Prime ∧ jacobiSym (2 ^ a + 1) q = 1))

theorem main : H1 → H2 → OMA.R_oeis_a235712_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 q hlo hhi
  by_cases h : q ≤ 450
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a235712_R1_H2_R1_H1_R1_H2_R1_H1_R1
