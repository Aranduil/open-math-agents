import FormalConjectures.OEIS.«183128»

-- Credit: Original solve by @philipsaint (PR #231).

/- Shortening of the retained cubic-coefficient proof. The degree truncation
   is adapted from the existing Hanna coefficient proofs, including the
   degree-two computation by @carl2sheriff and @science-prince. -/
-- Source: OeisA183129.a_3 (d7d74224), original solve @harshshah1618 PR #154.
open PowerSeries OeisA183128 Finset.Nat

theorem OMA.solution : type_of% @OeisA183128.a_3 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2,3})] <;>
    (try rintro (_|_|_|_|d)) <;>
    simp [pow_succ, coeff_mul, antidiagonal_succ] <;>
    simp [hannaLog]
  decide +kernel
