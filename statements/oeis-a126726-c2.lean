-- corrects: oeis-a126726
import Mathlib

/-!
# A126726: squares with n binary digits, with the index of the data

Sources: https://oeis.org/A126726 and https://oeis.org/A190568 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition by
@ecirak42.

A126726 (offset 0): "Number of squares (of nonnegative integers) that require n binary (base-2)
digits"; data 0, 2, 0, 1, 1, 2, 2, 4, 4, 7, 9, 14, ...
A190568 (offset -1): "Number of squares between powers of 2, floor(sqrt(2^(n+1))) -
floor(sqrt(2^n))"; data 1, 0, 1, 0, 2, 1, 3, 3, 5, 6, 10, 13, ...
Formula line of A126726 (R. J. Mathar, May 21 2025):
"Conjecture: a(n) = A190568(n)-(-1)^n for n>0".

Formalization notes.
* Zero is written with one binary digit, so `binaryDigits x = x.log2 + 1`.
* `squareCount n` counts the nonnegative roots `k < 2^n` whose square has `n` binary digits; a
  square with `n` digits is less than `2^n`, and its root is at most the square.
* `betweenPowers m` is A190568(m) for `m >= 0`, by the defining formula of that entry.

What changed. The former edition used A190568 at the printed index, and with that index the line
fails against the data of the two entries (n = 2: A190568(2) - 1 = -1, while a(2) = 0). The data
agree with the line when A190568 is taken one place earlier: a(2) = 0 = A190568(1) - 1,
a(3) = 1 = A190568(2) + 1, a(4) = 1 = A190568(3) - 1, a(9) = 7 = A190568(8) + 1. At n = 1 the
shifted line fails as well (a(1) = 2 because 0 and 1 both have one digit, while
A190568(0) + 1 = 1), so the range starts at n = 2. This edition states that form, the corrected
form named by the project's review of the former edition: a(n) = A190568(n-1) - (-1)^n for
every n >= 2.
-/

namespace OMA.S_oeis_a126726_c2

/-- Number of binary digits in x, with one digit for zero. -/
def binaryDigits (x : Nat) : Nat := x.log2 + 1

/-- A126726 counts nonnegative roots whose square has n digits. Such a
square is less than 2^n, and its root is at most the square. -/
def squareCount (n : Nat) : Nat :=
  ((List.range (2 ^ n)).filter (fun k => binaryDigits (k * k) == n)).length

/-- A190568 at a nonnegative index, using its defining difference
of integer square roots. -/
def betweenPowers (n : Nat) : Nat :=
  Nat.sqrt (2 ^ (n + 1)) - Nat.sqrt (2 ^ n)

/-- Mathar's line with A190568 taken one place earlier, for n >= 2. -/
theorem main :
    ∀ n : Nat, 2 ≤ n →
      (squareCount n : Int) = (betweenPowers (n - 1) : Int) - (-1 : Int) ^ n := by
  sorry

end OMA.S_oeis_a126726_c2
