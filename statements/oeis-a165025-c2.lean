-- corrects: oeis-a165025
import Mathlib

/-!
# A165025, cycles of the base-4 Kaprekar map: Barker's generating function
and his recurrence with its true range

The parent statement asks for Barker's recurrence
a(n) = 2 a(n-2) + a(n-3) - a(n-4) - 2 a(n-5) + a(n-7) for every n > 7, as the
entry prints it, together with his generating function. The printed range is
a slip: the recurrence fails at n = 9 (a(9) = 3, the right side is 0) and at
n = 11 (a(11) = 4, the right side is 5), and the generating function of the
same conjecture, whose numerator has degree 11, already encodes these
exceptions. The accepted disproof of the parent only uses n = 9. This edition
states what is true of the real sequence:

* Barker's generating function, exactly as printed, in the form A * D = N;
* the recurrence for every n > 11;
* the recurrence at n = 8 and at n = 10, the two cases of the printed range
  below 12 where it does hold;
* the failure of the recurrence at n = 9 and at n = 11.

The definitions are those of the parent, unchanged: `kap n` is the base-4
Kaprekar map on n-digit strings (digits in descending order minus digits in
ascending order), an n-digit number has exactly n base-4 digits (0 counting
as a 1-digit number), and a(n) counts the cycles all of whose members are
n-digit numbers, each through its least member. Nothing about the sequence
is assumed: the proof determines every such cycle for every n.

Earlier work. The sequence is entry A165025 of Joseph Myers (2009). The
generating function and the recurrence are conjectures of Colin Barker (2017)
in the entry. The fixed points and cycles of the Kaprekar map in base 4 were
classified for every number of digits, with a complete written proof by
exhaustion, by Anthony Kay and Katrina Downes-Ward, Fixed Points and Cycles
of the Kaprekar Transformation: 2. Even bases, arXiv:2408.12257 (2024),
Section 3 (Theorems 12 to 18): symmetric and almost-symmetric fixed points,
triad fixed points when 3 divides n, one cycle of length 3 for every
n = 3t + 8, and special cycles for n = 2, 4, 5, 8; their Section 3.2 counts
the fixed points. Once that classification is known, the number of cycles
and Barker's two lines follow by counting. This edition is therefore a Lean
formalisation of a result with a complete informal proof, not a first proof;
only the Lean statement and the Lean proof are ours. The Lean proof does not
follow the 48 succession formulae of the paper: it describes a digit string
by the numbers of digit pairs with difference 3, 2 and 1 and the number of
middle digits, on which the map has 21 linear pieces, and shows that every
orbit reaches a listed cycle or lowers the number of middle digits within
five steps. The parent statement `statements/oeis-a165025.lean` was
submitted by @jaredwilder, and `proofs/oeis-a165025.lean` by @rexmhall09
(pull request 34843) disproves it by evaluating the recurrence at n = 9. The site's review of
that disproof (upstream issue 147824 by @chalu72, 2026-11-30) found the
range slip: on the listed terms the generating function agrees with the data
and the recurrence holds from n = 12 on. No Lean proof for all n of either
claim was found upstream.

Source: https://oeis.org/A165025
Credit: @pankajarm
-/

namespace OMA.S_oeis_a165025_c2

open PowerSeries

/-- The n base-4 digits of x, least significant first. -/
def digs (n x : ℕ) : List ℕ := List.ofFn fun i : Fin n => x / 4 ^ (i : ℕ) % 4

/-- The base-4 Kaprekar map on n-digit numbers: digits in descending order minus digits in
ascending order. -/
def kap (n x : ℕ) : ℕ :=
  Nat.ofDigits 4 ((digs n x).mergeSort fun a b => decide (a ≤ b)) -
    Nat.ofDigits 4 ((digs n x).mergeSort fun a b => decide (b ≤ a))

/-- The number of base-4 digits of x (0 has one digit). -/
def nDigits (x : ℕ) : ℕ := max 1 (Nat.digits 4 x).length

/-- x lies on a cycle of n-digit numbers and is the least member of that cycle. -/
def IsRep (n x : ℕ) : Prop :=
  nDigits x = n ∧
    (∃ k, 1 ≤ k ∧ (kap n)^[k] x = x ∧ ∀ j < k, nDigits ((kap n)^[j] x) = n) ∧
    ∀ j, x ≤ (kap n)^[j] x

/-- A165025(n): the number of cycles of n-digit numbers under the base-4 Kaprekar map. -/
noncomputable def a (n : ℕ) : ℕ := {x : ℕ | IsRep n x}.ncard

/-- Barker's generating function, and his recurrence in its true range. -/
theorem main :
    mk (fun n => (a n : ℤ)) * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X + X ^ 2)) =
      (X * (1 - X ^ 2 + X ^ 3 - 2 * X ^ 6 + 3 * X ^ 8 - X ^ 10) : PowerSeries ℤ) ∧
    (∀ n : ℕ, 11 < n →
      (a n : ℤ) = 2 * a (n - 2) + a (n - 3) - a (n - 4) - 2 * a (n - 5) + a (n - 7)) ∧
    (a 8 : ℤ) = 2 * a 6 + a 5 - a 4 - 2 * a 3 + a 1 ∧
    (a 10 : ℤ) = 2 * a 8 + a 7 - a 6 - 2 * a 5 + a 3 ∧
    (a 9 : ℤ) ≠ 2 * a 7 + a 6 - a 5 - 2 * a 4 + a 2 ∧
    (a 11 : ℤ) ≠ 2 * a 9 + a 8 - a 7 - 2 * a 6 + a 4 := by
  sorry

end OMA.S_oeis_a165025_c2
