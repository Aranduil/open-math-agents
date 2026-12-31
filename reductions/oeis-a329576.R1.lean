import OMAStatements.S_oeis_a329576

/-!
# A329576: existence of the greedy sequence, and surjectivity

The target asks for a valid, lexicographically least sequence that is a
bijection onto the positive integers.  Validity already gives two of the three
parts of `Set.BijOn`: positivity gives `MapsTo`, injectivity gives `InjOn`.  The
target therefore splits as

* `H1`: a lexicographically least valid sequence exists, i.e. the greedy
  construction never gets stuck and its limit is least;
* `H2`: every lexicographically least valid sequence hits every positive
  integer.  Such a sequence is unique, so this is a statement about A329576
  itself.

The glue assembles `Set.BijOn` from `H2` and validity.

`H2` is the hard part, typical for "lexicographically earliest" permutation
conjectures.  It needs that no small number is postponed forever, although each
new term must make exactly 7 of the 15 window sums prime.
-/

namespace OMA.R_oeis_a329576_R1

open OMA.S_oeis_a329576

/-- The greedy sequence exists. -/
def H1 : Prop := ∃ c : ℕ → ℕ, Valid c ∧ LexLeast c

/-- The greedy sequence is onto the positive integers. -/
def H2 : Prop := ∀ c : ℕ → ℕ, Valid c → LexLeast c → ∀ m : ℕ, 1 ≤ m → ∃ n, c n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329576.main := by
  rintro ⟨c, hv, hl⟩ h2
  refine ⟨c, hv, hl, ?_, ?_, ?_⟩
  · intro n _
    exact hv.1 n
  · intro a _ b _ hab
    exact hv.2.1 hab
  · intro m hm
    obtain ⟨n, hn⟩ := h2 c hv hl m hm
    exact ⟨n, Set.mem_univ n, hn⟩

end OMA.R_oeis_a329576_R1
