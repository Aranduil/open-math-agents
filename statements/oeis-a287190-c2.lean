-- corrects: oeis-a287190
import Mathlib

/-!
# A287190, corrected edition: diagonal of Rule 253 from the corner to the origin, in base 10

Source: https://oeis.org/A287190 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, May 22 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Binary representation of the diagonal from the corner to the origin of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 253", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there:
"G.f.: (1 + 10*x - 101*x^2 + 100*x^3 + 111*x^4 - 1100*x^6) /
((1 - x)*(1 + x)*(1 - 10*x)*(1 + 10*x)).", "a(n) = 11 for n>2 and even.",
"a(n) = 10*(10^n - 1)/9 for n>2 and odd." and "a(n) = 101*a(n-2) - 100*a(n-4) for n>4."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 253, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (-n, -n), ..., (0, 0) of stage n are read as decimal
digits with the corner most significant (the entry's "binary representation" is this string of
zeros and ones written as a decimal numeral). The sequence starts at index 0. The generating
function is cross-multiplied in ℤ⟦X⟧; the odd closed form is stated in ℚ.

What changed. The former edition took the recurrence for all n > 4, as printed. That fails at
n = 6 (a(6) = 11, while 101*a(4) - 100*a(2) = 1111), and it contradicts the printed generating
function, whose numerator has degree 6. Here the recurrence is asked for n > 6, the range that
the generating function gives. The generating function and the two closed forms are unchanged.
-/

namespace OMA.S_oeis_a287190_c2

open PowerSeries

/-- Synchronous evolution on the integer plane from one ON cell. -/
def state (r : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t+1, x, y =>
    let s := state r t
    r.testBit ((s x y).toNat + 2 * ((s (x-1) y).toNat + (s (x+1) y).toNat +
      (s x (y-1)).toNat + (s x (y+1)).toNat))

/-- Read the diagonal from corner to origin, most significant digit first. -/
def digits (r n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), ((state r n ((i : ℤ) - n) ((i : ℤ) - n)).toNat : ℤ) * 10 ^ (n-i)

def a (n : ℕ) : ℤ := digits 253 n

theorem main :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + 10 * X - 101 * X ^ 2 + 100 * X ^ 3 + 111 * X ^ 4 - 1100 * X ^ 6) ∧
    (∀ n : ℕ, 2 < n → n % 2 = 0 → a n = 11) ∧
    (∀ n : ℕ, 2 < n → n % 2 = 1 → (a n : ℚ) = 10 * (10 ^ n - 1) / 9) ∧
    (∀ n : ℕ, 6 < n → a n = 101 * a (n - 2) - 100 * a (n - 4)) := by
  sorry

end OMA.S_oeis_a287190_c2
