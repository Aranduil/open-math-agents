-- corrects: oeis-a282412
import Mathlib

/-!
# A282412, corrected edition: x-axis of Rule 467 from the origin to the right edge, in base 10

Source: https://oeis.org/A282412 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Feb 15 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Binary representation of the x-axis, from the origin to the right edge, of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 467", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "a(n) = (1 + (-1)^n)*(10^(1+n)-1) / 18 for n>1.", "a(n) =
101*a(n-2) - 100*a(n-4) for n>3." and "G.f.: (1+10*x+10*x^2-1010*x^3+1000*x^5) / ((1 - x)*(1 +
x)*(1 - 10*x)*(1 + 10*x))."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 467, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (0, 0), ..., (n, 0) of stage n are read as decimal digits
with the origin most significant (the entry's "binary representation" is this string of zeros
and ones written as a decimal numeral). The closed form uses the exact integer quotient. The
sequence starts at index 0. The generating function is cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 3, as printed. That fails at n
= 5 (a(5) = 0, while 101*a(3) - 100*a(1) = -1000) and contradicts the printed generating
function, whose numerator has degree 5. Here the recurrence is asked for n > 5, the range that
the generating function gives. The other clauses are unchanged.
-/

namespace OMA.S_oeis_a282412_c2

open PowerSeries

/-- One step of the two-dimensional outer totalistic Rule 467 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 467 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 467 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A282412(n): the cells (0, 0)..(n, 0) of stage n read in base 10 from origin to right edge. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n (i : ℤ) 0).toNat * 10 ^ (n - i)

/-- Barker's closed-form, recurrence, and generating function conjectures for A282412. -/
theorem main :
    (∀ n : ℕ, 1 < n → (a n : ℤ) = (1 + (-1 : ℤ) ^ n) * (10 ^ (1 + n) - 1) / 18) ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 101 * a (n - 2) - 100 * a (n - 4)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + 10 * X + 10 * X ^ 2 - 1010 * X ^ 3 + 1000 * X ^ 5 := by
  sorry

end OMA.S_oeis_a282412_c2
