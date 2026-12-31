-- corrects: oeis-a283645
import Mathlib

/-!
# A283645, corrected edition: x-axis of Rule 694 from the origin to the right edge, in base 10

Source: https://oeis.org/A283645 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Mar 14 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Binary representation of the x-axis, from the origin to the right edge, of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 694", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "G.f.: (1 + 11*x + x^2 - 89*x^3 + x^4 - 89*x^5 + 1001*x^6 +
8911*x^7 - 100*x^9 + 1000*x^10 + 9000*x^11 + 10000000*x^15) / ((1 - x)*(1 + x)*(1 - 10*x)*(1 +
10*x)*(1 + x^2)*(1 + x^4))." and "a(n) = 100*a(n-2) + a(n-8) - 100*a(n-10) for n>11."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 694, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (0, 0), ..., (n, 0) of stage n are read as decimal digits
with the origin most significant (the entry's "binary representation" is this string of zeros
and ones written as a decimal numeral). The sequence starts at index 0. The generating function
is cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 11, as printed. That fails at n
= 15 (a(15) = 1011001110110011, while the right side is 1011001100110011) and it contradicts the
printed generating function, whose numerator has degree 15. Here the recurrence is asked for n >
15, the range that the generating function gives. The generating function clause is unchanged.
-/

namespace OMA.S_oeis_a283645_c2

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
  ∑ i ∈ Finset.range (n+1), ((state r n (i : ℤ) 0).toNat : ℤ) * 10 ^ (n-i)

def a (n : ℕ) : ℤ := digits 694 n

theorem main :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2) * (1
      + X ^ 4)) = 1 + 11 * X + X ^ 2 - 89 * X ^ 3 + X ^ 4 - 89 * X ^ 5 + 1001 * X ^ 6
      + 8911 * X ^ 7 - 100 * X ^ 9 + 1000 * X ^ 10 + 9000 * X ^ 11 + 10000000 * X ^ 15) ∧
    (∀ n : ℕ, 15 < n → a n = 100 * a (n - 2) + a (n - 8) - 100 * a (n - 10)) := by
  sorry

end OMA.S_oeis_a283645_c2
