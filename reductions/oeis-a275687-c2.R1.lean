import OMAStatements.S_oeis_a275687_c2

/-!
# A275687 vs A133449: from "member of a quadruple" to "start of a consecutive quadruple"

`a n` is built from the least `10 ^ n`-digit **member** of a sexy prime quadruple;
`b n` from the least `10 ^ n`-digit **start** of four *consecutive* primes spaced by 6.
The two definitions differ in exactly two ways, and this file makes each one a hypothesis.

* `H1` (the boundary): below or at any `10 ^ n`-digit quadruple member there is a
  `10 ^ n`-digit quadruple *start*.  This fails only if a quadruple straddles
  `10 ^ (10 ^ n - 1)`, putting a member but no start of its own into the window.
* `H2` (consecutiveness): below or at any `10 ^ n`-digit quadruple start there is a
  `10 ^ n`-digit *consecutive* quadruple start.  This is the arithmetic heart.

The glue needs nothing else.  Every consecutive quadruple start is a quadruple start and
hence a member (take `i = 0`), so the `b`-set is contained in the `a`-set and
`sInf` of the `a`-set is at most `sInf` of the `b`-set.  `H1` then `H2`, applied to the
`a`-minimum, produce a consecutive start at or below it, giving the other inequality.
If the `a`-set is empty the `b`-set is too, and both infima are `0`.

## Why the split is the right one

A sexy quadruple need **not** consist of consecutive primes: of the 703 quadruple starts
above 5 and below `3·10⁶`, 256 (36%) have an extra prime strictly inside, the first being
`(11, [13, 19])`, `(41, [43])`, `(61, [71])`, `(601, [617])`, `(641, [643])`, `(1091, [1093])`.
So `H2` is a real condition, not a formality.

The interior of `(p, p + 18)` holds six odd numbers `p+2, p+4, p+8, p+10, p+14, p+16`.
For a start `p > 5` the four primes `p + 6i` are nonzero mod 3 and mod 5, which forces
`p ≡ 1 (mod 5)` — checked against all 703 starts above — and then:

* mod 3 kills `p+2, p+8, p+14` when `p ≡ 1 (mod 3)`, else `p+4, p+10, p+16`;
* mod 5 kills `p+4` and `p+14`.

Exactly two interior slots survive in either case: `p+10, p+16` when `p ≡ 1 (mod 3)` and
`p+2, p+8` when `p ≡ 2 (mod 3)`.  The failure rate of `H2` should therefore be about
`C / log p` with `C` near `2 · 2.3`, and that is what it measures as — `rate · log p` over the
bands `10²–10³, …, 10⁶–10⁷` is `3.8, 5.2, 4.3, 5.0, 4.7`.

This is the reason to expect the conjecture.  The first quadruple of decimal length `10 ^ n`
sits near `10 ^ (10 ^ n - 1)`, where `log p ≈ 2.30 · 10 ^ n`, so `H2` should fail at a given `n`
with probability about `2.0 · 10 ^ (-n)`.  That series converges geometrically: the expected
number of failures over all `n ≥ 4` is only `2.3 · 10⁻⁴`.

`H1` is far safer still.  Parity and `p ≡ 1 (mod 5)` leave `10 ^ (10 ^ n - 1) - 9` as the only
number in `[10 ^ (10 ^ n - 1) - 18, 10 ^ (10 ^ n - 1))` that can start a quadruple, and it is
composite for `n = 1, 2, 3`.

## Numerics

A275687 reads `0, 9561, 70495851, 465621162291` at `n = 0, 1, 2, 3`.  A133449(k) is indexed by
`10k` digits, so the conjecture's `A133449(10 ^ (n-1))` is the value at `10 ^ n` digits, as here.
A133449 reads `9561` at `k = 1` and `70495851` at `k = 10`, matching `a 1` and `a 2`.  The `n = 1`
quadruple `10⁹ + 9561 + 6i` was also checked to have no prime strictly inside it.
-/

namespace OMA.R_oeis_a275687_c2_R1

open OMA.S_oeis_a275687_c2

/-- The boundary: a `10 ^ n`-digit quadruple member never undercuts every `10 ^ n`-digit
quadruple start. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∀ p : ℕ,
    10 ^ (10 ^ n - 1) ≤ p → p < 10 ^ (10 ^ n) → IsQuadrupleMember p →
    ∃ q : ℕ, 10 ^ (10 ^ n - 1) ≤ q ∧ q < 10 ^ (10 ^ n) ∧ q ≤ p ∧ IsQuadrupleStart q

/-- Consecutiveness: a `10 ^ n`-digit quadruple start never undercuts every `10 ^ n`-digit
*consecutive* quadruple start. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ∀ q : ℕ,
    10 ^ (10 ^ n - 1) ≤ q → q < 10 ^ (10 ^ n) → IsQuadrupleStart q →
    ∃ r : ℕ, 10 ^ (10 ^ n - 1) ≤ r ∧ r < 10 ^ (10 ^ n) ∧ r ≤ q ∧ IsConsecutiveQuadrupleStart r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275687_c2.main := by
  intro h1 h2 n hn
  have hsub : {p : ℕ | 10 ^ (10 ^ n - 1) ≤ p ∧ p < 10 ^ (10 ^ n) ∧ IsConsecutiveQuadrupleStart p}
      ⊆ {p : ℕ | 10 ^ (10 ^ n - 1) ≤ p ∧ p < 10 ^ (10 ^ n) ∧ IsQuadrupleMember p} := by
    rintro r ⟨hr1, hr2, hr3⟩
    exact ⟨hr1, hr2, r, 0, by norm_num, hr3.1, by simp⟩
  have key : sInf {p : ℕ | 10 ^ (10 ^ n - 1) ≤ p ∧ p < 10 ^ (10 ^ n) ∧ IsQuadrupleMember p}
      = sInf {p : ℕ | 10 ^ (10 ^ n - 1) ≤ p ∧ p < 10 ^ (10 ^ n)
          ∧ IsConsecutiveQuadrupleStart p} := by
    by_cases hAne : {p : ℕ | 10 ^ (10 ^ n - 1) ≤ p ∧ p < 10 ^ (10 ^ n)
        ∧ IsQuadrupleMember p}.Nonempty
    · obtain ⟨hp1, hp2, hp3⟩ := Nat.sInf_mem hAne
      obtain ⟨q, hq1, hq2, hqle, hq3⟩ := h1 n hn _ hp1 hp2 hp3
      obtain ⟨r, hr1, hr2, hrle, hr3⟩ := h2 n hn _ hq1 hq2 hq3
      have hrB : r ∈ {p : ℕ | 10 ^ (10 ^ n - 1) ≤ p ∧ p < 10 ^ (10 ^ n)
          ∧ IsConsecutiveQuadrupleStart p} := ⟨hr1, hr2, hr3⟩
      refine le_antisymm (Nat.sInf_le (hsub (Nat.sInf_mem ⟨r, hrB⟩))) ?_
      exact le_trans (Nat.sInf_le hrB) (le_trans hrle hqle)
    · rw [Set.not_nonempty_iff_eq_empty] at hAne
      rw [hAne, Set.subset_eq_empty hsub hAne]
  unfold a b
  rw [key]

end OMA.R_oeis_a275687_c2_R1
