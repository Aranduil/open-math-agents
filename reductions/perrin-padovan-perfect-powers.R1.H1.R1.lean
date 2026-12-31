import OMAReductions.R_perrin_padovan_perfect_powers_R1
import Mathlib

/-!
# Splitting the odd-index Perrin squares at index 2001

Source: https://lefttosolve.com/math/p/perrin-padovan-perfect-powers

Step `perrin-padovan-perfect-powers.R1.H1` asks that no odd-index Perrin number is a square `y^2`
with `y ≥ 2`. For `n < 1000` (indices up to `2001`) this is a finite kernel computation. It is proved
in this file as `H1_holds`. The indices from `n = 1000` on are the open part `H2`.
-/

namespace OMA.R_perrin_padovan_perfect_powers_R1_H1_R1

open OMA.S_perrin_padovan_perfect_powers

/-- The kernel table: each value is below `4` or is not a square. -/
lemma table : ∀ n < 1000,
    perrin (2 * n + 1) < 4 ∨ (perrin (2 * n + 1)).sqrt ^ 2 ≠ perrin (2 * n + 1) := by
  set_option maxRecDepth 100000 in decide +kernel

/-- The indices `n < 1000`. -/
def H1 : Prop :=
  ∀ n y : ℕ, n < 1000 → 2 ≤ y → perrin (2*n+1) ≠ y^2

/-- The indices `n ≥ 1000`. -/
def H2 : Prop :=
  ∀ n y : ℕ, 1000 ≤ n → 2 ≤ y → perrin (2*n+1) ≠ y^2

theorem H1_holds : H1 := by
  intro n y hn hy he
  rcases table n hn with h | h
  · have : 4 ≤ y ^ 2 := by nlinarith
    omega
  · apply h
    rw [he, Nat.sqrt_eq']

theorem main : H1 → H2 → OMA.R_perrin_padovan_perfect_powers_R1.H1 := by
  intro h1 h2 n y hy
  by_cases hlt : n < 1000
  · exact h1 n y hlt hy
  · exact h2 n y (by omega) hy

end OMA.R_perrin_padovan_perfect_powers_R1_H1_R1
