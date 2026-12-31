-- corrects: oeis-a283647
import Mathlib

/-!
# A283647, corrected edition: x-axis of Rule 694 from the origin to the right edge

Source: https://oeis.org/A283647 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Mar 14 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Decimal representation of the x-axis, from the origin to the right edge, of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 694", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "G.f.: (1 + 3*x + x^2 - x^3 + x^4 - x^5 + 9*x^6 + 7*x^7 -
4*x^9 + 8*x^10 + 8*x^11 + 128*x^15) / ((1 - x)*(1 + x)*(1 - 2*x)*(1 + 2*x)*(1 + x^2)*(1 +
x^4))." and "a(n) = 4*a(n-2) + a(n-8) - 4*a(n-10) for n>11."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 694, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (0, 0), ..., (n, 0) of stage n are read as binary digits
with the origin most significant. The sequence starts at index 0. The generating function is
cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 11, as printed. That fails at n
= 15 (a(15) = 46003, while the right side is 45875) and it contradicts the printed generating
function, whose numerator has degree 15. Here the recurrence is asked for n > 15, the range that
the generating function gives. The generating function clause is unchanged.
-/

namespace OMA.S_oeis_a283647_c2

open PowerSeries

/-- Synchronous evolution on the integer plane from one ON cell. -/
def state (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t+1, x, y =>
    let s := state r t
    r.testBit ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat))

/-- Read the central row from origin to right edge, most significant digit first. -/
def digits (r n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), ((state r n (i : ℤ) 0).toNat : ℤ) * 2 ^ (n-i)

def a (n : ℕ) : ℤ := digits 694 n

theorem main :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + X ^ 2) * (1
      + X ^ 4)) = 1 + 3 * X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + 9 * X ^ 6 + 7 * X ^ 7 - 4 * X ^ 9
      + 8 * X ^ 10 + 8 * X ^ 11 + 128 * X ^ 15) ∧
    (∀ n : ℕ, 15 < n → a n = 4 * a (n - 2) + a (n - 8) - 4 * a (n - 10)) := by
  sorry

end OMA.S_oeis_a283647_c2
