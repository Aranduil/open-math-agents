-- corrects: oeis-a285613
import Mathlib

/-!
# A285613, corrected edition: diagonal of Rule 62 from the origin to the corner, in base 10

Source: https://oeis.org/A285613 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Apr 23 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Binary representation of the diagonal from the origin to the corner of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 62", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "G.f.: (1 - 100*x^2 + 1000*x^4) / ((1 - 10*x)*(1 - 10*x^2)).",
"a(n) = (10^n - 10^(n/2)) / 9 for n>1 and even.",
"a(n) = (10^n - 10^(n/2+1/2)) / 9 for n>1 and odd." and
"a(n) = 10*a(n-1) + 10*a(n-2) - 100*a(n-3) for n>2."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 62, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (0, 0), ..., (n, n) of stage n are read as decimal digits
with the origin most significant (the entry's "binary representation" is this string of zeros
and ones written as a decimal numeral). The sequence starts at index 0. The generating function
is cross-multiplied in ℤ⟦X⟧; the closed forms are stated in ℚ, with (n + 1) / 2 for the odd
exponent n/2 + 1/2.

What changed. The former edition took the recurrence for all n > 2, as printed. That fails at
n = 4 (a(4) = 1100, while 10*a(3) + 10*a(2) - 100*a(1) = 100), and it contradicts the printed
generating function, whose numerator has degree 4. Here the recurrence is asked for n > 4, the
range that the generating function gives. The generating function and the two closed forms are
unchanged.
-/

namespace OMA.S_oeis_a285613_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 62 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), ((state n (j : ℤ) (j : ℤ)).toNat : ℤ) * 10 ^ (n - j)

theorem main :
    (PowerSeries.mk a * ((1 - 10 * X) * (1 - 10 * X ^ 2)) =
      (1 - 100 * X ^ 2 + 1000 * X ^ 4 : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = (10 ^ n - 10 ^ (n / 2)) / 9) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = (10 ^ n - 10 ^ ((n + 1) / 2)) / 9) ∧
    (∀ n : ℕ, 4 < n → a n = 10 * a (n - 1) + 10 * a (n - 2) - 100 * a (n - 3)) := by
  sorry

end OMA.S_oeis_a285613_c2
