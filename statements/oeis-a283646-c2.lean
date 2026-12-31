-- corrects: oeis-a283646
import Mathlib

/-!
# A283646, corrected edition: x-axis of Rule 694 from the left edge to the origin

Source: https://oeis.org/A283646 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Mar 14 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Decimal representation of the x-axis, from the left edge to the origin, of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 694", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "G.f.: (1 + 3*x + 4*x^2 + 10*x^3 + 16*x^4 + 40*x^5 + 72*x^6 +
152*x^7 - 128*x^9 + 128*x^10 - 128*x^11 + 256*x^15) / ((1 - x)*(1 + x)*(1 - 2*x)*(1 + 2*x)*(1 +
4*x^2)*(1 + 16*x^4))." and "a(n) = a(n-2) + 256*a(n-8) - 256*a(n-10) for n>11."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 694, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (-n, 0), ..., (0, 0) of stage n are read as binary digits
with the left edge most significant. The sequence starts at index 0. The generating function is
cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 11, as printed. That fails at n
= 15 (a(15) = 52685, while the right side is 52429) and it contradicts the printed generating
function, whose numerator has degree 15. Here the recurrence is asked for n > 15, the range that
the generating function gives. The generating function clause is unchanged.
-/

namespace OMA.S_oeis_a283646_c2

open PowerSeries

/-- Synchronous evolution on the integer plane from one ON cell. -/
def state (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t+1, x, y =>
    let s := state r t
    r.testBit ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat))

/-- Read the central row from left edge to origin, most significant digit first. -/
def digits (r n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), ((state r n ((i : ℤ) - n) 0).toNat : ℤ) * 2 ^ (n-i)

def a (n : ℕ) : ℤ := digits 694 n

theorem main :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2) * (1
      + 16 * X ^ 4)) = 1 + 3 * X + 4 * X ^ 2 + 10 * X ^ 3 + 16 * X ^ 4 + 40 * X ^ 5 + 72 * X ^ 6
      + 152 * X ^ 7 - 128 * X ^ 9 + 128 * X ^ 10 - 128 * X ^ 11 + 256 * X ^ 15) ∧
    (∀ n : ℕ, 15 < n → a n = a (n - 2) + 256 * a (n - 8) - 256 * a (n - 10)) := by
  sorry

end OMA.S_oeis_a283646_c2
