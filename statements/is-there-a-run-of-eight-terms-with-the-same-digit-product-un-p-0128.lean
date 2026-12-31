import Mathlib

/-!
# Is there a run of eight terms with the same digit product under n → n + P(n)?

Source: https://oeis.org/A340907
Credit: @Debjit99op

Let `P(n)` be the product of the decimal digits of a positive integer `n` (so `P(n) = 0` if
`n` has a digit `0`). Do there exist positive integers `n` and `p` such that `P(n + i p) = p`
for all `i ∈ {0, 1, ..., 7}`? Equivalently, can eight successive terms of the iteration
`n ↦ n + P(n)` have the same nonzero digit product?
-/

namespace OMA.S_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128

/-- Product of the decimal digits of `n`. -/
def digitProduct (n : Nat) : Nat := (Nat.digits 10 n).prod

theorem main : ∃ n p : Nat, 0 < n ∧ 0 < p ∧ ∀ i : Fin 8, digitProduct (n + (i : Nat) * p) = p := by
  sorry

end OMA.S_is_there_a_run_of_eight_terms_with_the_same_digit_product_un_p_0128
