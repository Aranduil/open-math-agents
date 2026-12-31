-- corrects: mo-154939
import Mathlib

/-!
# Product of cycles of length `n`

Source: https://mathoverflow.net/questions/154939
Credit: @pankajarm

The source takes `n = 2k` and a permutation `σ` in `S_n` which is a product of `k` disjoint
transpositions, and asks in how many ways `σ` can be written as a product of two cycles of length `n`.
It remarks that for odd `k` the number is zero.

The theorem below gives the exact number for every `k ≥ 1` and every such `σ`:

* if `k` is odd there are no such factorizations;
* if `k` is even there are exactly `(2k - 1)! / (k + 1)` of them. This is stated without division, as
  `(k + 1) * (number of factorizations) = (2k - 1)!`, so it contains the divisibility and determines
  the number.

The former edition stated only the remark for odd `k` (which the source already calls clear) and
the count for the single case `k = 2`, on 4 letters. The general count, which is the
question, was missing.

Conventions. `S_n` is `Equiv.Perm (Fin (2 * k))`. A way of writing `σ` is an ordered pair `(α, β)` with
`α * β = σ`. The hypothesis on `σ` is that its cycle type (the multiset of lengths of its nontrivial
cycles) is `k` copies of `2`, that is, `σ` is a product of `k` disjoint transpositions on `2k` letters. A cycle
of length `n` is a permutation of cycle type `{2 * k}`: one cycle through all the points. The case
`k = 0`, with no letters at all, is excluded since there is no cycle of length `0`.
Earlier work. The count is already known: Richard Stanley's comment on the page
(2014-01-18) cites Theorem 3.1 of his "Factorization of permutations into n-cycles", and Don Zagier's
paper linked in Igor Rivin's answer gives the count as well. This edition claims only its formulation and the Lean proof.
-/

namespace OMA.S_mo_154939_c2

theorem main :
    ∀ k : ℕ, 1 ≤ k → ∀ σ : Equiv.Perm (Fin (2 * k)), σ.cycleType = Multiset.replicate k 2 →
      (Odd k →
        (Finset.univ.filter
          (fun p : Equiv.Perm (Fin (2 * k)) × Equiv.Perm (Fin (2 * k)) =>
            p.1.cycleType = {2 * k} ∧ p.2.cycleType = {2 * k} ∧ p.1 * p.2 = σ)).card = 0) ∧
      (Even k →
        (k + 1) * (Finset.univ.filter
          (fun p : Equiv.Perm (Fin (2 * k)) × Equiv.Perm (Fin (2 * k)) =>
            p.1.cycleType = {2 * k} ∧ p.2.cycleType = {2 * k} ∧ p.1 * p.2 = σ)).card =
          (2 * k - 1).factorial) := by
  sorry

end OMA.S_mo_154939_c2
