-- corrects: oeis-a282413
import Mathlib

/-!
# A282413, corrected edition: x-axis of Rule 467 from the left edge to the origin

Source: https://oeis.org/A282413 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Feb 15 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Decimal representation of the x-axis, from the left edge to the origin, of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 467", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "a(n) = 2^(n+1)-1 for n>1 and even.", "a(n) = 0 for n>1 and
odd.", "a(n) = 5*a(n-2) - 4*a(n-4) for n>3." and "G.f.: (1 + x + 2*x^2 - 5*x^3 + 4*x^5) / ((1 -
x)*(1 + x)*(1 - 2*x)*(1 + 2*x))."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 467, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (-n, 0), ..., (0, 0) of stage n are read as binary digits
with the left edge most significant. The sequence starts at index 0. The generating function is
cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 3, as printed. That fails at n
= 5 (a(5) = 0, while 5*a(3) - 4*a(1) = -4) and contradicts the printed generating function,
whose numerator has degree 5. Here the recurrence is asked for n > 5, the range that the
generating function gives. The other clauses are unchanged.
-/

namespace OMA.S_oeis_a282413_c2

open PowerSeries

/-- One step of the two-dimensional outer totalistic Rule 467 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 467 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 467 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A282413(n): the cells (-n, 0)..(0, 0) of stage n read in binary from left edge to origin. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - n) 0).toNat * 2 ^ (n - i)

/-- Barker's closed forms, recurrence, and generating function conjectures for A282413. -/
theorem main :
    (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℤ) = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 0) ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + X + 2 * X ^ 2 - 5 * X ^ 3 + 4 * X ^ 5 := by
  sorry

end OMA.S_oeis_a282413_c2
