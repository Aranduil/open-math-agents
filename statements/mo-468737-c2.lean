-- corrects: mo-468737
import Mathlib

/-!
# The sixth-powers-of-odd-primes reduction from Exact 3-Cover to Subset Sum is not correct

Source: https://mathoverflow.net/questions/468737/could-i-possibly-exploit-distinct-odd-primes-raised-to-6-to-solve-exact-three-co
Credit: @pankajarm

The source proposes a reduction from Exact 3-Cover (X3C) to Subset Sum. An X3C instance is a set
`S` of `N = 3m` elements and a collection `C` of 3-element subsets of `S`; it is a yes-instance when
some members of `C` cover every element of `S` exactly once. The reduction replaces the `i`-th
element of `S` by `pᵢ⁶`, where `pᵢ` is the `i`-th odd prime, maps every triple of `C` to the sum of
the images of its three elements, and asks whether some sub-collection of these numbers (each
triple used at most once) sums to the target `p₁⁶ + ⋯ + p_N⁶`. The triples are first filtered
(sorted, no duplicates, no repeated elements, no elements outside `S`); here `C` is a finite set of
3-element subsets of `S`, which is exactly what the filter leaves. The source asks whether this
reduction is correct, and in particular whether the conjecture it relies on (distinct triples of
distinct odd primes have distinct sums of sixth powers) is true.

The theorem below answers the main question: the reduction is NOT correct.

* An exact cover always gives a subset-sum solution (the easy direction holds for every instance).
* The converse fails: for `m = 7` (the first 21 odd primes `3, …, 79`) there is a collection `C` of
  nine triples such that every element of `S` lies in some triple of `C`, the nine triple sums are
  pairwise distinct (so the instance is not broken by a collision of triple sums, i.e. the failure
  does not come from a violation of the conjecture), `C` has no exact cover, and yet a
  sub-collection of the triple sums adds up to the target. The arithmetic behind it is
  `2·53⁶ + 2·67⁶ + 73⁶ = 19⁶ + 29⁶ + 41⁶ + 71⁶ + 79⁶`: the chosen triples use `53` and `67` three
  times, `73` twice, and `19, 29, 41, 71, 79` not at all.

So the failure shown here does not depend on the sixth-power conjecture: the conjecture only rules
out two single triples with equal sums, while a subset-sum solution may use an element several
times and another one never.

Earlier work. The conjecture itself is false, and that was proved in Lean before this edition, by
chalu72 in issue #373819 of this project (26 December 2026; branch `mo-468737-corrected` of that
author's copy of the project, commit dc7f8f44a6), with the six different odd primes in
`379⁶ + 2837⁶ + 4253⁶ = 1237⁶ + 2531⁶ + 4283⁶`. That answers the source's question about the
conjecture; it is not restated here. That report follows issue #122064 (jswiergo, 29 November 2026),
which pointed out that the former edition checks only twelve primes. Neither states whether the
reduction is correct, which is what the theorem below settles, on an instance where all triple sums
are different.

The informal question whether such properties of numbers could help solve X3C faster is not
formalized.

Conventions: elements of `S` are `Fin (3 * m)`, counted from `0`, and element `i` is sent to
`(oddPrime i)⁶` with `oddPrime 0 = 3`, `oddPrime 1 = 5`, … (so the source's `pᵢ`, counted from 1,
is `oddPrime (i - 1)`). A sub-collection is a subset `T ⊆ C`; distinct triples with equal sums are
still distinct items, as in the source's list.

The former edition only checked that the twelve sixth powers of the first twelve odd primes give
220 pairwise distinct triple sums (`primes.length = 12 ∧ encoded.length = 220 ∧ encoded.Nodup`);
it said nothing about the correctness of the reduction.
-/

namespace OMA.S_mo_468737_c2

/-- The `i`-th odd prime, counted from `0`: `oddPrime 0 = 3`, `oddPrime 1 = 5`, `oddPrime 2 = 7`. -/
noncomputable def oddPrime (i : ℕ) : ℕ := Nat.nth (fun p => Nat.Prime p ∧ p ≠ 2) i

/-- The number the reduction attaches to a triple `t`: the sum of `(oddPrime i)⁶` over `i ∈ t`. -/
noncomputable def tripleSum {N : ℕ} (t : Finset (Fin N)) : ℕ := ∑ i ∈ t, oddPrime i ^ 6

/-- The Subset Sum target `∑_{i < N} (oddPrime i)⁶`. -/
noncomputable def target (N : ℕ) : ℕ := ∑ i : Fin N, oddPrime i ^ 6

/-- The X3C instance `C` is a yes-instance: some members of `C` cover every element exactly once. -/
def HasExactCover {N : ℕ} (C : Finset (Finset (Fin N))) : Prop :=
  ∃ T ⊆ C, ∀ x : Fin N, ∃! t, t ∈ T ∧ x ∈ t

/-- The Subset Sum instance produced by the reduction is a yes-instance: the numbers of some
sub-collection of the triples (each used at most once) add up to the target. -/
def SubsetSumYes {N : ℕ} (C : Finset (Finset (Fin N))) : Prop :=
  ∃ T ⊆ C, ∑ t ∈ T, tripleSum t = target N

theorem main :
    (∀ (m : ℕ) (C : Finset (Finset (Fin (3 * m)))), (∀ t ∈ C, t.card = 3) →
      HasExactCover C → SubsetSumYes C) ∧
    ∃ (m : ℕ) (C : Finset (Finset (Fin (3 * m)))), (∀ t ∈ C, t.card = 3) ∧
      (∀ x : Fin (3 * m), ∃ t ∈ C, x ∈ t) ∧ Set.InjOn tripleSum (C : Set (Finset (Fin (3 * m)))) ∧
      ¬ HasExactCover C ∧ SubsetSumYes C := by
  sorry

end OMA.S_mo_468737_c2
