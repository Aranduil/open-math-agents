-- corrects: oeis-a279877
import Mathlib

/-!
# A279877, corrected edition: x-axis of Rule 213 from the left edge to the origin, in base 10

Source: https://oeis.org/A279877 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Dec 2016.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Binary representation of the x-axis, from the left edge to the origin, of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 213", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "a(n) = 111*a(n-2)-1110*a(n-4)+1000*a(n-6) for n>6." and
"G.f.: (1 +10*x -101*x^2 -10*x^3 +111*x^4 -1110*x^6 +1000*x^8) /
((1 -x)*(1 +x)*(1 -10*x)*(1 +10*x)*(1 -10*x^2))."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 213, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (-n, 0), ..., (0, 0) of stage n are read as decimal digits
with the left edge most significant (the entry's "binary representation" is this string of
zeros and ones written as a decimal numeral). The sequence
starts at index 0. The generating function is cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 6, as printed. That fails at n
= 8 (a(8) = 11111, while 111*a(6) - 1110*a(4) + 1000*a(2) = 10111) and contradicts the printed
generating function, whose numerator has degree 8. Here the recurrence is asked for n > 8, the
range that the generating function gives. The generating function is unchanged.
-/

namespace OMA.S_oeis_a279877_c2

open PowerSeries

/-- One step of the two-dimensional outer totalistic Rule 213 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 213 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 213 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A279877(n): the x-axis cells (-n, 0)..(0, 0) of stage n read in base 10. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - n) 0).toNat * 10 ^ (n - i)

/-- Barker's recurrence and generating function conjectures for A279877. -/
theorem main :
    (∀ n : ℕ, 8 < n → (a n : ℤ) = 111 * a (n - 2) - 1110 * a (n - 4) + 1000 * a (n - 6)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2)) =
      1 + 10 * X - 101 * X ^ 2 - 10 * X ^ 3 + 111 * X ^ 4 - 1110 * X ^ 6 + 1000 * X ^ 8 := by
  sorry

end OMA.S_oeis_a279877_c2
