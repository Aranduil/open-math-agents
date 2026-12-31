-- corrects: oeis-a281217
import Mathlib

/-!
# A281217, corrected edition: x-axis of Rule 342 from the origin to the right edge

Source: https://oeis.org/A281217 (OEIS Foundation, CC BY-SA 4.0).
Conjecture: Karl V. Keller, Jr., Sep 27 2021.
Credit: corrected version by @Masquer; the definitions are those of the former edition
by @longling12.

The entry: "Decimal representation of the x-axis, from the origin to the right edge, of the
n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 342", based on
the 5-celled von Neumann neighborhood." It is "Initialized with a single black (ON) cell at
stage zero." The formula printed there:
"Conjecture: a(n) = floor(16^(floor(n/4)+1)/15)*((n+1) mod 2) +
52*floor(16^(floor(n/4))/15)*0^((n+3) mod 4) + 7*floor(16^(floor(n/4)+1)/15)*0^((n+1) mod 4)."

Formalization notes. Stage zero has one ON cell at the origin. The rule updates the whole
integer plane using bit c + 2s of 342, with s the number of ON cells among the four orthogonal
neighbours and c the centre. The cells (0, 0), ..., (n, 0) of stage n are read as binary digits
with the origin most significant. The sequence starts at index 0, and 0^0 = 1.

What changed. The former edition took the middle term as printed, 52*floor(16^k/15) with
k = floor(n/4). That is false for every n = 4k + 1: the printed formula gives 0, 52, 884, ...
where the data have a(1) = 3, a(5) = 55, a(9) = 887. Here the factor 52 stands inside the
floor, floor(52*16^k/15), which is the reading named by the project's review of the former
edition and the one that reproduces the data (3, 55, 887, 14199 at n = 1, 5, 9, 13). The other
two terms are unchanged.
-/

namespace OMA.S_oeis_a281217_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 342 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), ((state n (j : ℤ) 0).toNat : ℤ) * 2 ^ (n - j)

theorem main :
    (∀ n : ℕ,
      let k := (⌊(n : ℚ) / 4⌋).toNat
      a n = ⌊(16 : ℚ) ^ (k + 1) / 15⌋ * (((n + 1) % 2 : ℕ) : ℤ) +
        ⌊52 * (16 : ℚ) ^ k / 15⌋ * (0 : ℤ) ^ ((n + 3) % 4) +
        7 * ⌊(16 : ℚ) ^ (k + 1) / 15⌋ * (0 : ℤ) ^ ((n + 1) % 4)) := by
  sorry

end OMA.S_oeis_a281217_c2
