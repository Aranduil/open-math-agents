-- corrects: oeis-a290526
import Mathlib

/-!
# A290526, corrected edition: diagonal of Rule 833 from the origin to the corner, in base 10

Source: https://oeis.org/A290526 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Aug 05 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Binary representation of the diagonal from the origin to the corner of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 833", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there:
"G.f.: (1 - 10*x^2 + 1010*x^3 - 11100*x^4 + 110000*x^6 - 100000*x^7) /
((1 - x)*(1 - 10*x)*(1 + 10*x)*(1 - 10*x^2))." and
"a(n) = a(n-1) + 110*a(n-2) - 110*a(n-3) - 1000*a(n-4) + 1000*a(n-5) for n>4."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 833, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (0, 0), ..., (n, n) of stage n are read as decimal digits
with the origin most significant (the entry's "binary representation" is this string of zeros
and ones written as a decimal numeral). The sequence starts at index 0. The generating function
is cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 4, as printed. That fails at
n = 6 and n = 7 (a(6) = 111 against -109889, a(7) = 11111111 against 11211111), and
it contradicts the printed generating function, whose numerator has degree 7. Here the
recurrence is asked for n > 7, the range that the generating function gives. The generating
function is unchanged.
-/

namespace OMA.S_oeis_a290526_c2

open PowerSeries

/-- One step of the 2D outer-totalistic cellular automaton with code 833
on the 5-cell von Neumann neighborhood. -/
def step (g : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 833 ((g x y).toNat + 2 *
    ((g (x - 1) y).toNat + (g (x + 1) y).toNat + (g x (y - 1)).toNat + (g x (y + 1)).toNat))

/-- Stage `n` of the automaton on `ℤ × ℤ` started from a single ON cell at `(0, 0)`. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- `A290526(n)`: diagonal cells `(0, 0)..(n, n)` at stage `n` read as base-10 digits. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n (i : ℤ) (i : ℤ)).toNat * 10 ^ (n - i)

theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2)) =
      1 - 10 * X ^ 2 + 1010 * X ^ 3 - 11100 * X ^ 4 + 110000 * X ^ 6 - 100000 * X ^ 7 ∧
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = a (n - 1) + 110 * a (n - 2) - 110 * a (n - 3) - 1000 * a (n - 4) +
        1000 * a (n - 5)) := by
  sorry

end OMA.S_oeis_a290526_c2
