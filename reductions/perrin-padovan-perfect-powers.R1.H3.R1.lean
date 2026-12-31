import OMAReductions.R_perrin_padovan_perfect_powers_R1
import Mathlib

/-!
# Splitting the Padovan squares at index 2000

Source: https://lefttosolve.com/math/p/perrin-padovan-perfect-powers

Step `perrin-padovan-perfect-powers.R1.H3` asks that the Padovan number `P n` is a square `y^2` with
`y ≥ 2` only for `n ∈ {6, 9, 11, 15}`. For `n < 2000` this is a finite kernel computation. It is
proved in this file as `H1_holds`. The indices `n ≥ 2000` are the open part `H2`.
-/

namespace OMA.R_perrin_padovan_perfect_powers_R1_H3_R1

open OMA.S_perrin_padovan_perfect_powers

/-- The kernel table: a listed index, a value below `4`, or a non-square. -/
lemma table : ∀ n < 2000,
    (n = 6 ∨ n = 9 ∨ n = 11 ∨ n = 15) ∨ padovan n < 4 ∨ (padovan n).sqrt ^ 2 ≠ padovan n := by
  set_option maxRecDepth 100000 in decide +kernel

/-- The indices `n < 2000`. -/
def H1 : Prop :=
  ∀ n y : ℕ, n < 2000 → 2 ≤ y → padovan n = y^2 → n = 6 ∨ n = 9 ∨ n = 11 ∨ n = 15

/-- The indices `n ≥ 2000`. -/
def H2 : Prop :=
  ∀ n y : ℕ, 2000 ≤ n → 2 ≤ y → padovan n = y^2 → n = 6 ∨ n = 9 ∨ n = 11 ∨ n = 15

theorem H1_holds : H1 := by
  intro n y hn hy he
  rcases table n hn with h | h | h
  · exact h
  · have : 4 ≤ y ^ 2 := by nlinarith
    omega
  · exact absurd (by rw [he, Nat.sqrt_eq']) h

theorem main : H1 → H2 → OMA.R_perrin_padovan_perfect_powers_R1.H3 := by
  intro h1 h2 n y hy he
  by_cases hlt : n < 2000
  · exact h1 n y hlt hy he
  · exact h2 n y (by omega) hy he

end OMA.R_perrin_padovan_perfect_powers_R1_H3_R1
