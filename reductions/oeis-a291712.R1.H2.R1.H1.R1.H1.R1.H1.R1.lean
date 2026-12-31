import OMAReductions.R_oeis_a291712_R1_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at x = 75.
-/

namespace OMA.R_oeis_a291712_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a291712 OMA.R_oeis_a291712_R1 Finset
open scoped Classical

def H1 : Prop :=
  ∀ x y : ℕ, x ≤ 75 → 1 ≤ x → x < y → ∃ n : ℕ,
    2*y ≤ ((((range n).filter (fun k => a (k+1) = y))).filter (fun r => (∃ s : ℕ, (s < r ∧ a (s+1) = x ∧ ∀ m, s < m → m < r → a (m+1) ≠ x) ∧ s % 2 ≠ r % 2))).card

def H2 : Prop :=
  ∀ x y : ℕ, 75 < x → x ≤ 150 → 1 ≤ x → x < y → ∃ n : ℕ,
    2*y ≤ ((((range n).filter (fun k => a (k+1) = y))).filter (fun r => (∃ s : ℕ, (s < r ∧ a (s+1) = x ∧ ∀ m, s < m → m < r → a (m+1) ≠ x) ∧ s % 2 ≠ r % 2))).card

theorem main : H1 → H2 → OMA.R_oeis_a291712_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 x y hhi
  by_cases h : x ≤ 75
  · exact h1 x y h
  · exact h2 x y (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a291712_R1_H2_R1_H1_R1_H1_R1_H1_R1
