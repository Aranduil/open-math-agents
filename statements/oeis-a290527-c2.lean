-- corrects: oeis-a290527
import Mathlib

/-!
# A290527, corrected edition: diagonal of Rule 833 from the corner to the origin

Source: https://oeis.org/A290527 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Aug 05 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Decimal representation of the diagonal from the corner to the origin of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 833", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there:
"G.f.: (1 - 2*x^2 + 5*x^3 - 7*x^4 + 6*x^6 - 4*x^7) / ((1 - x)*(1 + x)*(1 - 2*x)*(1 - 2*x^2)).",
"a(n) = 2^(n/2+1) * (2^(n/2) - 1) for n>2 and even.", "a(n) = 2^(n+1) - 1 for n>2 and odd." and
"a(n) = 2*a(n-1) + 3*a(n-2) - 6*a(n-3) - 2*a(n-4) + 4*a(n-5) for n>4."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 833, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (-n, -n), ..., (0, 0) of stage n are read as binary digits
with the corner most significant. The sequence starts at index 0. The generating function is
cross-multiplied in ℤ⟦X⟧. The closed forms are stated in ℕ (no subtraction there goes below 0).

What changed. The former edition took the recurrence for all n > 4, as printed. That fails at
n = 6 and n = 7 (a(6) = 112 against 106, a(7) = 255 against 259), and it contradicts the printed
generating function, whose numerator has degree 7. Here the recurrence is asked for n > 7, the
range that the generating function gives. The generating function and the two closed forms are
unchanged.
-/

namespace OMA.S_oeis_a290527_c2

open PowerSeries

/-- One step of the two-dimensional outer totalistic Rule 833 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 833 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 833 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A290527(n): the diagonal cells (-n, -n)..(0, 0) of stage n read in binary. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat * 2 ^ (n - i)

/-- Barker's generating function and closed forms for A290527, and his recurrence for n > 7. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 2 * X ^ 2)) =
      1 - 2 * X ^ 2 + 5 * X ^ 3 - 7 * X ^ 4 + 6 * X ^ 6 - 4 * X ^ 7 ∧
    (∀ n : ℕ, 2 < n → n % 2 = 0 → a n = 2 ^ (n / 2 + 1) * (2 ^ (n / 2) - 1)) ∧
    (∀ n : ℕ, 2 < n → n % 2 = 1 → a n = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = 2 * a (n - 1) + 3 * a (n - 2) - 6 * a (n - 3) - 2 * a (n - 4) +
        4 * a (n - 5)) := by
  sorry

end OMA.S_oeis_a290527_c2
