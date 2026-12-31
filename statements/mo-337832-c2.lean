-- corrects: mo-337832
import Mathlib

/-!
# Invertibility modulo an infinite intersection of closed ideals in a C*-algebra

Source: https://mathoverflow.net/questions/337832 (asked in August 2019).
Credit: @pankajarm

The question: let `𝒜` be a (unital) `C*`-algebra and `𝒥_k`, `k ∈ S`, closed two-sided ideals of
`𝒜`, with `S` possibly uncountable. An element `A` is invertible modulo an ideal `𝒥` if there is
`B` with `AB - I ∈ 𝒥` and `BA - I ∈ 𝒥`. Is `A` invertible modulo `⋂_{k ∈ S} 𝒥_k` if and only if
`A` is invertible modulo every `𝒥_k` and the set of generalized inverses is bounded in `𝒜`? The
asker says the finite case is easy and asks for the general case.

Stated here, for every unital `C*`-algebra `𝒜` (Mathlib's `CStarAlgebra`), every index type `S`
and every family of closed two-sided ideals:

1. `A` is invertible modulo `⋂_k 𝒥_k` if and only if there are a bound `M` and, for each `k`, an
   inverse `B_k` of `A` modulo `𝒥_k` with `‖B_k‖ ≤ M`. ("The set of generalized inverses is
   bounded" is read as: one inverse can be chosen modulo each ideal so that the chosen inverses
   form a bounded set. Every inverse modulo `𝒥_k` differs from a chosen one by an element of
   `𝒥_k`, so a bound on the quotient norms gives such a choice with bound `M + 1`.)
2. The bound cannot be dropped: in the `C*`-algebra of bounded sequences `ℕ →ᵇ ℂ` with the closed
   ideals `𝒥_k = {f | f k = 0}`, the sequence `a k = 1 / (k + 1)` is invertible modulo every
   `𝒥_k` but not modulo their intersection.
3. The asker's side question, whether the `C*`-property is needed: it is. There are a commutative
   unital complex Banach algebra, a family of closed ideals and an element `a` that has, modulo
   each ideal, an inverse of norm at most `1`, but no inverse modulo their intersection. (The
   proof uses bounded continuous functions on `ℂ` that are holomorphic on the open unit disc, `a`
   equal to `z` on the closed disc, and the ideals of functions vanishing at a point `w` of the
   unit circle; the constant `conj w` inverts `a` there, while an inverse modulo the intersection
   would give a holomorphic `a b - 1` that vanishes on the circle and equals `-1` at `0`,
   against the maximum principle.)

Earlier edition: the merged statement `mo-337832` states only the finite case, which the asker
calls easy; the site's community review flagged it (issue 235968, 2026-12-09).

Earlier work: Part 1 is settled on paper twice. The asker proves it in the question itself (the
map into the product of the quotients `𝒜/𝒥_k` with the sup norm, plus the isomorphism theorem)
and asks for a more elementary proof; ckpxgfnksd-max's comment on upstream issue 235968
(2026-12-09) gives an explicit inverse with the best bound and the example `C([0,1])` with
`A(x) = x` for why the bound is needed (Part 2 here is an example of the same kind). The
MathOverflow page has no answer, and the Banach-algebra example of Part 3 was not found published
(the Math StackExchange copy of the question, 3315346, has no answer either). The inverse used
in the Lean proof of Part 1 is ckpxgfnksd-max's formula `B = f(A*A) A*` with
`f(t) = 1/max(t, η²)`, written here with another cut-off (`t ↦ 1/max(t, e)`). What differs is
only the verification: it is done inside `𝒜` with the continuous functional calculus (a cut-off
`χ`, the distance of `χ(a*a)` to the ideal, and closedness of the ideal), not in the quotient
`C*`-algebras. Only the Lean proofs are claimed for Parts 1 and 2.
-/

namespace OMA.S_mo_337832_c2

/-- Part 1: the equivalence for closed ideals; Part 2: the bound is needed; Part 3: it fails in
Banach algebras. -/
theorem main :
    (∀ (𝒜 : Type) [CStarAlgebra 𝒜] (S : Type) (J : S → TwoSidedIdeal 𝒜),
      (∀ k, IsClosed (J k : Set 𝒜)) → ∀ a : 𝒜,
        (∃ b : 𝒜, ∀ k, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k) ↔
          ∃ M : ℝ, ∀ k, ∃ b : 𝒜, ‖b‖ ≤ M ∧ a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k) ∧
    (∃ (J : ℕ → TwoSidedIdeal (BoundedContinuousFunction ℕ ℂ)) (a : BoundedContinuousFunction ℕ ℂ),
      (∀ k, IsClosed (J k : Set (BoundedContinuousFunction ℕ ℂ))) ∧ (∀ k f, f ∈ J k ↔ f k = 0) ∧
      (∀ k, a k = 1 / ((k : ℂ) + 1)) ∧
      (∀ k, ∃ b : BoundedContinuousFunction ℕ ℂ, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k) ∧
      ¬ ∃ b : BoundedContinuousFunction ℕ ℂ, ∀ k, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k) ∧
    (∃ (𝔅 : Type) (_ : NormedCommRing 𝔅) (_ : NormedAlgebra ℂ 𝔅) (_ : CompleteSpace 𝔅)
      (S : Type) (J : S → TwoSidedIdeal 𝔅) (a : 𝔅),
      (∀ k, IsClosed (J k : Set 𝔅)) ∧
      (∀ k, ∃ b : 𝔅, ‖b‖ ≤ 1 ∧ a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k) ∧
      ¬ ∃ b : 𝔅, ∀ k, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k) := by
  sorry

end OMA.S_mo_337832_c2
