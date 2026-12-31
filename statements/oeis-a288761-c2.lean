-- corrects: oeis-a288761
import Mathlib

/-!
# A288761, corrected edition: diagonal of Rule 501 from the origin to the corner, in base 10

Source: https://oeis.org/A288761 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Jun 15 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Binary representation of the diagonal from the origin to the corner of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 501", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there:
"G.f.: (1 + x - x^2 + 10*x^3 + 1000*x^4 - 1000*x^6 - 1000000*x^7 + 1000000*x^9) /
((1 - x)*(1 + x)*(1 - 10*x)*(1 + 10*x)).", "a(n) = 11*10^(n - 1) for n>5 and even.",
"a(n) = (10^n - 10)/90 for n>5 and odd." and "a(n) = 101*a(n-2) - 100*a(n-4) for n>4."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 501, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (0, 0), ..., (n, n) of stage n are read as decimal digits
with the origin most significant (the entry's "binary representation" is this string of zeros
and ones written as a decimal numeral). The sequence starts at index 0. The generating function
is cross-multiplied in ℤ⟦X⟧; the odd closed form uses the exact integer quotient.

What changed. The former edition took the recurrence for all n > 4, as printed. That fails at
n = 6 (a(6) = 1100000, while 101*a(4) - 100*a(2) = 1101000) and again at n = 7 and n = 9, and
it contradicts the printed generating function, whose numerator has degree 9. Here the
recurrence is asked for n > 9, the range that the generating function gives. The generating
function and the two closed forms are unchanged.
-/

namespace OMA.S_oeis_a288761_c2

open PowerSeries

/-- One step of the two-dimensional outer totalistic Rule 501 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 501 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 501 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A288761(n): the diagonal cells (0, 0)..(n, n) of stage n read in base 10. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n (i : ℤ) (i : ℤ)).toNat * 10 ^ (n - i)

/-- Barker's generating function, closed forms, and recurrence conjectures for A288761. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + X - X ^ 2 + 10 * X ^ 3 + 1000 * X ^ 4 - 1000 * X ^ 6 - 1000000 * X ^ 7 +
      1000000 * X ^ 9 ∧
    (∀ n : ℕ, 5 < n → n % 2 = 0 → a n = 11 * 10 ^ (n - 1)) ∧
    (∀ n : ℕ, 5 < n → n % 2 = 1 → (a n : ℤ) = (10 ^ n - 10) / 90) ∧
    (∀ n : ℕ, 9 < n → (a n : ℤ) = 101 * a (n - 2) - 100 * a (n - 4)) := by
  sorry

end OMA.S_oeis_a288761_c2
