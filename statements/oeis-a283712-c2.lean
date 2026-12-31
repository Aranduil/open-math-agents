-- corrects: oeis-a283712
import Mathlib

/-!
# A283712, corrected edition: x-axis of Rule 758 from the left edge to the origin, in base 10

Source: https://oeis.org/A283712 (OEIS Foundation, CC BY-SA 4.0).
Conjectures: Colin Barker, Dec 10 2017.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Binary representation of the x-axis, from the left edge to the origin, of the n-th
stage of growth of the two-dimensional cellular automaton defined by "Rule 758", based on the
5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at stage
zero." Barker's conjectures there: "G.f.: (1 + 10*x + 90*x^2 + 1000*x^3 - 1000*x^4 + 1000*x^6 -
10000*x^7 + 110000*x^8) / ((1 - x)*(1 - 10*x)*(1 + 10*x)*(1 + 100*x^2))." and "a(n) = a(n-1) +
10000*a(n-4) - 10000*a(n-5) for n>4."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 758, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (-n, 0), ..., (0, 0) of stage n are read as decimal
digits with the left edge most significant (the entry's "binary representation" is this string
of zeros and ones written as a decimal numeral). The sequence starts at index 0. The generating
function is cross-multiplied in ℤ⟦X⟧.

What changed. The former edition took the recurrence for all n > 4, as printed. That fails at n
= 6 (a(6) = 1011101, while the right side is 1010101) and it contradicts the printed generating
function, whose numerator has degree 8. Here the recurrence is asked for n > 8, the range that
the generating function gives. The generating function clause is unchanged.
-/

namespace OMA.S_oeis_a283712_c2

open PowerSeries

/-- One step of the two-dimensional outer totalistic Rule 758 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 758 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 758 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A283712(n): the cells (-n, 0)..(0, 0) of stage n read in base 10 from left edge to origin. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - n) 0).toNat * 10 ^ (n - i)

/-- Barker's conjectures for A283712. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      1 + 10 * X + 90 * X ^ 2 + 1000 * X ^ 3 - 1000 * X ^ 4 + 1000 * X ^ 6 - 10000 * X ^ 7 +
      110000 * X ^ 8 ∧
    (∀ n : ℕ, 8 < n → (a n : ℤ) = a (n - 1) + 10000 * a (n - 4) - 10000 * a (n - 5)) := by
  sorry

end OMA.S_oeis_a283712_c2
