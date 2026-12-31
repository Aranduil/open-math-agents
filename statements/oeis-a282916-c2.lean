-- corrects: oeis-a282916
import Mathlib

/-!
# OEIS A282916: Barker's conjectures for the x-axis (origin to right edge, base 10) of Rule 529

Source: https://oeis.org/A282916
Formalization: @longling12 (drafted with AI assistance)

Entry A282916 (Robert Price, Feb 24 2017), offset 0: Binary representation of the x-axis, from the origin to the right edge, of the n-th stage of growth of the two-dimensional cellular automaton defined by Rule 529, based on the 5-celled von Neumann neighborhood. Initialized with a single black (ON) cell
at stage zero.
Conjectures from Colin Barker, Feb 25 2017:
a(n) = 100*a(n-2) + a(n-4) - 100*a(n-6) for n>6.
G.f.: (1 + 1099*x^4 + 100000*x^5 - 1098900*x^6 - 10000000*x^10) / ((1 - x)*(1 + x)*(1 - 10*x)*(1 + 10*x)*(1 + x^2)).

Modeling notes:
* Rule 529 uses Wolfram's outer totalistic code on the 5-cell von Neumann neighborhood (kernel
  {{0,2,0},{2,1,2},{0,2,0}}): a cell's next state is bit c + 2*s of 529, where c is its current
  state and s is the number of ON orthogonal neighbors.
* At stage 0 only the origin (0, 0) in Z^2 is ON; every stage updates all cells of Z^2.
* At stage n, a(n) reads (0, 0)..(n, 0) in base 10 from origin to right edge.
* The generating function identity A(x) = N(x)/D(x) is stated as A(x) * D(x) = N(x) in PowerSeries Z.

What changed in this edition: only the range of the recurrence, from `6 < n` as printed to `10 < n`. In the printed
range the recurrence fails at n = 10; at n = 10 it gives 110011100, while a(10) = 100011100. The generating function has a
numerator of degree 10, so it gives the recurrence exactly from n = 11 on. Everything else is as in the former edition.
-/

namespace OMA.S_oeis_a282916_c2

open PowerSeries

/-- One step of the two-dimensional outer totalistic Rule 529 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 529 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 529 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A282916(n): the cells (0, 0)..(n, 0) of stage n read in base 10 from origin to right edge. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n (i : ℤ) 0).toNat * 10 ^ (n - i)

/-- Barker's conjectures for A282916. -/
theorem main :
    (∀ n : ℕ, 10 < n → (a n : ℤ) = 100 * a (n - 2) + a (n - 4) - 100 * a (n - 6)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2)) =
      1 + 1099 * X ^ 4 + 100000 * X ^ 5 - 1098900 * X ^ 6 - 10000000 * X ^ 10 := by
  sorry

end OMA.S_oeis_a282916_c2
