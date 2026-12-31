-- corrects: mo-360945
import Mathlib

/-!
# A reducible quadratic along a linear recurrence in a field of 2^m elements

Source: https://mathoverflow.net/questions/360945
Credit: @pankajarm

The post takes a_1, a_2 in the finite field with 2^m elements, with a_1^2 ≠ a_2, puts
a_{k+2} = a_1 a_{k+1} + a_k (the recurrence as the asker corrected it in the comments, after a
commenter pointed out that the first version a_{k+2} = a_{k+1} + a_k has period 3), and asks: is
there always an element a among a_1, ..., a_{2^m} for which x^2 + a x + 1 is reducible over the
field. The asker reports computer evidence for small fields.

The former edition `mo-360945` states this for every m, and it was settled by a disproof
(proofs/mo-360945.lean, by caa1982, pull request 26726 of the upstream repository) that takes
m = 5 and a_1 = 1. With a_1 = 1 the corrected recurrence is again the first version
a_{k+2} = a_{k+1} + a_k with period 3, so that counterexample lives in the case the asker had
corrected away, and the site review flagged it for that reason. A search over all fields with
m ≤ 9 finds no counterexample with a_1 ≠ 1 (this search is not part of the Lean proof).

This edition states that the answer is still no when a_1 is neither 0 nor 1: in the field with
2^10 elements there are a_1 ∉ {0, 1} and a_2 ≠ a_1^2 such that x^2 + a_k x + 1 is irreducible
for every k from 1 to 2^10. In the proof a_1 is a primitive cube root of unity, the sequence has
period 5, and each of its five values a has absolute trace of 1/a equal to 1. This counterexample
is not on the page; the page has no answer post.

Conventions, the same as in the former edition: the field is any field K with 2^10 elements, the
sequence is `seq a₁ a₂ k = a_{k+1}` indexed from 0, so a_1, ..., a_{2^10} are `seq a₁ a₂ k` for
k < 2^10, and the polynomial is `X^2 + C a * X + 1` in `K[X]`.
-/

namespace OMA.S_mo_360945_c2

open Polynomial

/-- The sequence `a_{k+1}` with `a_{k+2} = a_1 a_{k+1} + a_k`. -/
def seq {K : Type} [Field K] (a₁ a₂ : K) : ℕ → K
  | 0 => a₁
  | 1 => a₂
  | k + 2 => a₁ * seq a₁ a₂ (k + 1) + seq a₁ a₂ k

theorem main :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K = 2 ^ 10 ∧
      ∃ a₁ a₂ : K, a₁ ≠ 0 ∧ a₁ ≠ 1 ∧ a₁ ^ 2 ≠ a₂ ∧
        ∀ k < 2 ^ 10, Irreducible (X ^ 2 + C (seq a₁ a₂ k) * X + 1 : K[X]) := by
  sorry

end OMA.S_mo_360945_c2
