-- corrects: mo-80085
import Mathlib

/-!
# The smallest maximal 3-AP-free subset of {1, ..., N} has order of magnitude √N

Source: https://mathoverflow.net/questions/80085
Credit: @pankajarm

The question: everyone knows the problem of the largest subset of `1, 2, ..., N` with no
arithmetic progression of length 3. What about the smallest *maximal* subset of `1, ..., N` with
no 3-term progression (maximal: no further number of `1, ..., N` can be added without creating
a progression)? There is a square root lower bound by a greedy counting argument and an upper
bound with exponent `log 2 / log 3` from the integers with no digit 2 in base 3. Is anything
better known, in either direction?

Stated here: the order of growth is determined. Writing `s(N)` for the smallest size of a
maximal 3-AP-free subset of `{1, ..., N}`, for every `N ≥ 1`
`√(N/2) ≤ s(N) ≤ 2 √N`.
So the square root lower bound is sharp up to a constant and the exponent `log 2 / log 3` is not.

Formalization. A set `S` of natural numbers is 3-AP-free when it has no `a < b < c` in `S` with
`a + c = 2 b`. It is a maximal 3-AP-free subset of `{1, ..., N}` when it is contained in
`{1, ..., N}`, is 3-AP-free, and adding any further element of `{1, ..., N}` destroys this.
`s N` is the least cardinality of such a set (an infimum over a set of natural numbers, which
is nonempty because any 3-AP-free set extends to a maximal one; since `sInf ∅ = 0` would make
the lower bound in `main` fail, `main` itself certifies that maximal sets exist).

Earlier work: the one answer on the page (Shahrooz Janbaz, not accepted) states that
`s(N) = Θ(√N)` and that `s(N) ≤ 2^⌈log_4 N⌉ ≤ 2 √N`, by adapting to integer intervals the
binary digit (base 4) construction of Lemma 3.3 of B. Csajbók and Z. L. Nagy, Small complete
3-term progression free sets in cyclic groups and vector spaces (2026); it also cites
B. Csajbók and Z. L. Nagy, Complete 3-term arithmetic progression free sets of small size in
vector spaces and other abelian groups (2025). The answer gives no details of the adaptation.
The construction used in the proof here is of that kind: the numbers whose base 4 digits are
all 0 or 1 (below `4^k`) form a 3-AP-free set `A` with largest element `L = (4^k - 1)/3` for
which every integer of `[-L, 2L]` is of the form `2v - u` with `u, v` in `A`; a translate of
`A ∪ (A + t)` with `2L + 1 ≤ t ≤ 3L + 1` is then a maximal 3-AP-free subset of `{1, ..., N}` of
size `2^(k+1) ≤ 2 √N`. The lower bound is the counting argument of the question: every number of `{1, ..., N}` is,
for some ordered pair `(a, b)` of elements of the maximal set, either `2b - a` (this includes the
elements of the set itself, with `a = b`, and both ways of extending a pair) or the midpoint
`(a + b)/2`, so `N ≤ 2 |S|^2`.

Earlier edition (statements/mo-80085.lean, stated by @Genbox, proved on upstream main by
@caa1982, pull request 92369): it checked only that the eight numbers below 27 with no digit 2
in base 3 contain no 3-term progression, which is the example the question starts from.
-/

namespace OMA.S_mo_80085_c2

/-- No three-term arithmetic progression `a < b < c`, `a + c = 2 b`, inside `S`. -/
def IsAPFree (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → a + c ≠ 2 * b

/-- `S` is a maximal 3-AP-free subset of `{1, ..., N}`. -/
def IsMaximalAPFree (N : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Icc 1 N ∧ IsAPFree S ∧
    ∀ x ∈ Finset.Icc 1 N, x ∉ S → ¬ IsAPFree (insert x S)

/-- `s(N)`: the smallest size of a maximal 3-AP-free subset of `{1, ..., N}`. -/
noncomputable def s (N : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ℕ, IsMaximalAPFree N S ∧ S.card = k}

/-- The order of growth of `s(N)` is `√N`. -/
theorem main : ∀ N : ℕ, 1 ≤ N →
    Real.sqrt ((N : ℝ) / 2) ≤ (s N : ℝ) ∧ (s N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  sorry

end OMA.S_mo_80085_c2
