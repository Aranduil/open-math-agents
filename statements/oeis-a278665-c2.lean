-- corrects: oeis-a278665
import Mathlib

/-!
# A278665, corrected edition: x-axis of Rule 62 from the origin to the right edge, in base 10

Source: https://oeis.org/A278665 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Nov 26 2016.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @jaredwilder.

The entry: "Binary representation of the x-axis, from the origin to the right edge, of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 62", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "a(n) = 10*a(n-1) + a(n-4) - 10*a(n-5) for n>7." and
"G.f.: (1 +x -99*x^2 -99*x^3 -100*x^4 +9900*x^5 +10000*x^6 -1000000*x^7 +1000000*x^10) /
((1 -x)*(1 +x)*(1 -10*x)*(1 +x^2))."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit 2s + c of 62, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (0, 0), ..., (n, 0) of stage n are read as decimal digits
with the origin most significant (the entry's "binary representation" is this string of zeros
and ones written as a decimal numeral). The sequence starts at index 0. The generating function
is cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 7, as printed. That fails at
n = 10 (a(10) = 101110011, while 10*a(9) + a(6) - 10*a(5) = 100110011), and it contradicts the
printed generating function, whose numerator has degree 10. Here the recurrence is asked for
n > 10, the range that the generating function gives. The generating function is unchanged.
-/

namespace OMA.S_oeis_a278665_c2

open PowerSeries

/-- The new state of a cell: bit 2s + c of the rule number. -/
def ca (rule : ℕ) (c : Bool) (s : ℕ) : Bool := Nat.testBit rule (2 * s + c.toNat)

/-- Stage t of Rule 62 from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y => ca 62 (state t x y)
      ((state t (x - 1) y).toNat + (state t (x + 1) y).toNat +
        (state t x (y - 1)).toNat + (state t x (y + 1)).toNat)

/-- A278665(n): the cells (x, 0) of stage n, x = 0, ..., n, read as base-10 digits. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (if state n ((k : ℤ)) 0 then 1 else 0) * 10 ^ (n - k)

/-- Barker's conjectures. -/
theorem main :
    (∀ n : ℕ, 10 < n → (a n : ℤ) = 10 * a (n - 1) + a (n - 4) - 10 * a (n - 5)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2)) =
      (1 + X - 99 * X ^ 2 - 99 * X ^ 3 - 100 * X ^ 4 + 9900 * X ^ 5 + 10000 * X ^ 6
        - 1000000 * X ^ 7 + 1000000 * X ^ 10 : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a278665_c2
