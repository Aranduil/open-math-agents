-- corrects: oeis-a287192
import Mathlib

/-!
# A287192, corrected edition: diagonal of Rule 253 from the corner to the origin

Source: https://oeis.org/A287192 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, May 22 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Decimal representation of the diagonal from the corner to the origin of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 253", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there:
"G.f.: (1 + 2*x - 5*x^2 + 4*x^3 + 7*x^4 - 12*x^6) / ((1 - x)*(1 + x)*(1 - 2*x)*(1 + 2*x)).",
"a(n) = 3 for n>2 and even.", "a(n) = 2*(2^n - 1) for n>2 and odd." and
"a(n) = 5*a(n-2) - 4*a(n-4) for n>4."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 253, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (-n, -n), ..., (0, 0) of stage n are read as binary digits
with the corner most significant. The sequence starts at index 0. The generating function is
cross-multiplied in ℤ⟦X⟧. The closed forms are stated in ℕ (no subtraction there goes below 0).

What changed. The former edition took the recurrence for all n > 4, as printed. That fails at
n = 6 (a(6) = 3, while 5*a(4) - 4*a(2) = 15), and it contradicts the printed generating
function, whose numerator has degree 6. Here the recurrence is asked for n > 6, the range that
the generating function gives. The generating function and the two closed forms are unchanged.
-/

namespace OMA.S_oeis_a287192_c2

open PowerSeries

/-- One step of the two-dimensional outer totalistic Rule 253 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 253 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 253 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A287192(n): the diagonal cells (-n, -n)..(0, 0) of stage n read in binary. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat * 2 ^ (n - i)

/-- Barker's generating function and closed forms for A287192, and his recurrence for n > 6. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + 2 * X - 5 * X ^ 2 + 4 * X ^ 3 + 7 * X ^ 4 - 12 * X ^ 6 ∧
    (∀ n : ℕ, 2 < n → n % 2 = 0 → a n = 3) ∧
    (∀ n : ℕ, 2 < n → n % 2 = 1 → a n = 2 * (2 ^ n - 1)) ∧
    (∀ n : ℕ, 6 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4)) := by
  sorry

end OMA.S_oeis_a287192_c2
