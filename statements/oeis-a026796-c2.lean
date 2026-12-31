-- corrects: oeis-a026796
import Mathlib

/-!
# A026796: Beck's partition identity, with the shift of the entry

Source: https://oeis.org/A026796 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition.

A026796 (offset 0): "Number of partitions of n in which the least part is 3"; data
0, 0, 0, 1, 0, 0, 1, 1, 1, 2, 2, 3, 4, 5, 6, 9, ...
Comment of the entry (George Beck, Aug 19 2017): "It appears that a(n+3) is the number of
partitions of n for which twice the number of ones is the number of parts."

Formalization notes.
* `a n` counts the partitions of `n` that contain the part 3 and have no part below 3.
* `b n` counts the partitions of `n` whose number of parts is twice the number of parts equal
  to 1. The empty partition of 0 is counted (0 = 2 * 0).
* The identity is stated for every `n ≥ 0`, as in the comment.

What changed. The former edition stated `a (n + 4) = b n`, which is false at `n = 0`
(a(4) = 0, while b(0) = 1 from the empty partition) and is not the shift of the entry. This
edition states the comment with its own shift, `a (n + 3) = b n`, the form named by the
project's review of the former edition. Check against the data: b(0..6) = 1, 0, 0, 1, 1, 1, 2
(for n = 6: 5+1 and 2+2+1+1 count, 4+1+1 does not), and a(3..9) = 1, 0, 0, 1, 1, 1, 2.
-/

namespace OMA.S_oeis_a026796_c2

open Multiset

abbrev LeastThree (n : ℕ) :=
  {p : Nat.Partition n // 3 ∈ p.parts ∧ ∀ x ∈ p.parts, 3 ≤ x}

abbrev Balanced (n : ℕ) :=
  {p : Nat.Partition n // 2 * p.parts.count 1 = p.parts.card}

instance (n : ℕ) : Fintype (LeastThree n) := by
  unfold LeastThree
  infer_instance

instance (n : ℕ) : Fintype (Balanced n) := by
  unfold Balanced
  infer_instance

def a (n : ℕ) : ℕ := Fintype.card (LeastThree n)

def b (n : ℕ) : ℕ := Fintype.card (Balanced n)

/-- Beck's identity: `a(n+3)` is the number of partitions of `n` for which twice the number of
ones is the number of parts. -/
theorem main : ∀ n : ℕ, a (n + 3) = b n := by
  sorry

end OMA.S_oeis_a026796_c2
