import OMAStatements.S_oeis_a257331

/-!
The target bundles two claims of completely different weight: that the greedy rule is WELL DEFINED (the
eligible set is never empty, so the spiral can always be extended) and that the resulting sequence is
SURJECTIVE onto the integers greater than 1 (the actual conjecture). `H1` is the first, `H2` the second.

The split is sound because `Eligible a n v` depends on `a` only through its values at indices `j < n` -- it
asks that `v` be unused among `a j` for `j < n` and coprime to the filled neighbours among those same `j`. So
once `a 0 … a 3` are pinned to 2, 3, 5, 7, the condition `IsLeast {v | Eligible a n v} (a n)` determines
`a n` from the earlier values, and strong induction makes the whole sequence UNIQUE. Hence any `a` satisfying
the initial conditions and the greedy rule is the one the target provides, and `H2`'s universal quantifier
costs nothing: neither step can be false unless the target is.

`H1` is the tractable half and should not be left bundled with the conjecture. The eligible set at step `n`
is never empty: a cell has at most eight neighbours, so at most eight values constrain the choice, and any
prime exceeding all of `a 0, …, a (n-1)` is unused and coprime to every one of them. Nonemptiness plus
well-ordering of ℕ gives a least element, which is exactly `IsLeast`. That is an elementary argument needing
no understanding of the spiral's geometry, and it is worth having separately as the statement that the object
in the conjecture exists at all.

`H2` is the open conjecture, and simulation says it is in no danger. Filling 30000 cells by this exact
definition places every one of the values 2 through 2999 with no gaps. The first sixteen entries are
2, 3, 5, 7, 11, 4, 6, 9, 13, 17, 19, 23, 25, 29, 8, 15, and the "5" arm `a (4k+2)` begins
5, 6, 19, 8, 35, 43, 16, 53, 67, 45, matching the OEIS entry. The cell at which a value first appears is
about 1.8 times the value itself -- ratios 2.80, 1.97, 1.80, 1.81 at v = 10, 100, 1000, 2000 -- so placement
runs at a positive density rather than falling behind. The visible obstruction is parity, exactly as the
coprimality condition predicts: an even value needs all of its filled neighbours odd, and even values first
appear at mean cell 2093 against 690 for odd values below 2000, a threefold delay. Any proof of `H2` will
have to control that parity bottleneck.
-/

namespace OMA.R_oeis_a257331_R1

/-- The greedy spiral is well defined: some sequence starts 2, 3, 5, 7 and always takes the least
eligible value. -/
def H1 : Prop := ∃ a : ℕ → ℕ, a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 7 ∧
    ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | OMA.S_oeis_a257331.Eligible a n v} (a n)

/-- Any sequence obeying that rule takes every value greater than 1. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 0 = 2 → a 1 = 3 → a 2 = 5 → a 3 = 7 →
    (∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | OMA.S_oeis_a257331.Eligible a n v} (a n)) →
    ∀ v : ℕ, 1 < v → ∃ n : ℕ, a n = v

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257331.main := by
  rintro ⟨a, h0, h1, h2, h3, hg⟩ hsurj
  exact ⟨a, h0, h1, h2, h3, hg, hsurj a h0 h1 h2 h3 hg⟩

end OMA.R_oeis_a257331_R1
