-- corrects: arxiv-2010.04071
import Mathlib

/-!
# Exact completeness threshold for the PLRS family `[1, …, 1, 0, …, 0, N]`

Source: E. Bołdyriew, J. Haviland, P. Lâm, J. Lentfer, S. J. Miller, F. Trejos Suárez,
*An Introduction to Completeness of Positive Linear Recurrence Sequences*,
https://arxiv.org/abs/2010.04071 (Fibonacci Quart. 58 (2020), no. 5), Section 3.

The site's text for this problem says: "Further, we conjecture bounds for other maximal last
coefficients in complete sequences in other families of PLRS's." Its problem page says what
counts as a solution: "for a family of coefficient patterns, the exact maximal last coefficient
N keeping the PLRS complete, with proof." The family studied in Section 3.1 and in Figure 1 of
the paper is `[1, …, 1, 0, …, 0, N]` (`g` ones, `k` zeros), and Conjecture 3.2 says: if
`[1^g, 0^k, N]` is complete, then so is `[1^(g+1), 0^k, N]`.

This edition corrects `arxiv-2010.04071` (statement by @dogaozden, pull request 73528), whose
statement is the 2L − 1 Conjecture (Conjecture 3.3) for all coefficient lists. It was disproved
with `L = 1` and the list `[3]` (pull request 73529), and review issue 143952 (@ricakristian11)
flags this as the degenerate case and suggests adding `2 ≤ L`. That repair would leave the
general conjecture, which does not answer the question above; this edition answers the
question for the family of Section 3.1 and settles the 2L − 1 Conjecture for `L ≥ 2` as well.
Here we state, for every `g, k, N ≥ 1`:

1. (exact threshold) the PLRS defined by `[1^g, 0^k, N]` is complete if and only if
   `N ≤ M g k := (a_(g+k) + 1) / 2^g`, where `a_m` is the coefficient of `z^m` in
   `1 / ((1 − z)² (1 − z − ⋯ − z^g))`; equality is allowed;
2. so the largest `N ≥ 1` for which it is complete is `⌊M g k⌋`;
3. `M g k < M (g + 1) k`;
4. Conjecture 3.2: completeness of `[1^g, 0^k, N]` implies completeness of `[1^(g+1), 0^k, N]`;
5. the 2L − 1 criterion of Conjecture 3.3 holds in this family: if Brown's gaps are `≥ 0` for
   `n ≤ 2L − 1` (`L = g + k + 1`), the sequence is complete;
6. for every such list there is a PLRS (the hypotheses above are not empty);
7. the 2L − 1 Conjecture is false for some `L ≥ 2`: for `L = 13` and
   `[1, 0, 2, 2, 1, 4, 1, 4, 2, 2, 3, 1, 2]` Brown's gaps are `≥ 0` up to `n = 28`, but
   `H_29 = 211520426` while `H_1 + ⋯ + H_28 = 211520424`, so `211520425` is not a sum of
   distinct terms. This list was found by a computer search made for this edition; we found no
   earlier counterexample with `L ≥ 2`, and it is not claimed to be the smallest (the search
   found none for `L ≤ 10`).

Credit: the theorem (parts 1 to 4) is due to T. Newton, *Brown-gap healing and exact
completeness thresholds for leading-unit positive linear recurrences*,
https://arxiv.org/abs/2611.10200 (6 November 2026), Theorems 1.1 and 1.2. The cases `g = 1`
and `g = 2` are Theorems 1.13 and 1.14 of the source, and its Theorem 1.15 covers all `g ≥ k`;
new in Newton's paper are the cases `3 ≤ g < k` and the monotonicity in `g`. The later arXiv
version of the longer paper (arXiv 2010.01655v2, Conjecture 3.1) lists the `g = 2` threshold
as a conjecture again. Brown's criterion is J. L. Brown, Jr., Amer. Math. Monthly 68 (1961).
Related work: the public Lean library rainwangphy/aftd formalizes the definitions of Newton's
paper and a length-two case, not the threshold formula; nothing is taken from it. Only the Lean
proof is new.

Formalization notes:
* `IsPLRS`, `brownGap` and `IsComplete` are copied from the parent statement (Definitions 1.1,
  2.3, 1.4 of the source). The coefficients `[1^g, 0^k, N]` are the function `fam g k N`, of
  which only the values at `1, …, g + k + 1` are used.
* `M g k` is a rational number; the power series is taken in `ℚ⟦X⟧`, where `⁻¹` is the inverse
  of a series with constant coefficient `1`.
-/

namespace OMA.S_arxiv_2010_04071_c2

open Finset PowerSeries

/-- `H` is the PLRS defined by the coefficients `[c 1, …, c L]` (Definition 1.1). -/
def IsPLRS (L : ℕ) (c H : ℕ → ℕ) : Prop :=
  0 < L ∧ 0 < c 1 ∧ 0 < c L ∧ H 1 = 1 ∧
    (∀ n, 1 ≤ n → n < L → H (n + 1) = (∑ i ∈ Icc 1 n, c i * H (n + 1 - i)) + 1) ∧
    ∀ n, L ≤ n → H (n + 1) = ∑ i ∈ Icc 1 L, c i * H (n + 1 - i)

/-- Brown's gap `B_{H,n} = 1 + ∑_{i=1}^{n-1} Hᵢ − Hₙ` (Definition 2.3). -/
def brownGap (H : ℕ → ℕ) (n : ℕ) : ℤ := 1 + ∑ i ∈ Ico 1 n, (H i : ℤ) - H n

/-- Every positive integer is a sum of distinct terms `Hᵢ`, `i ≥ 1` (Definition 1.4). -/
def IsComplete (H : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i) ∧ ∑ i ∈ S, H i = m

/-- The coefficient list `[1, …, 1, 0, …, 0, N]` with `g` ones and `k` zeros:
`c i = 1` for `1 ≤ i ≤ g`, `c (g + k + 1) = N`, and `c i = 0` otherwise. -/
def fam (g k N : ℕ) (i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ g then 1 else if i = g + k + 1 then N else 0

/-- The threshold `M g k = (1 + [z^(g+k)] 1 / ((1 − z)² (1 − z − ⋯ − z^g))) / 2^g`. -/
noncomputable def M (g k : ℕ) : ℚ :=
  (coeff (g + k) (((1 - X) ^ 2 * (1 - ∑ j ∈ Icc 1 g, (X : ℚ⟦X⟧) ^ j))⁻¹) + 1) / 2 ^ g

theorem main :
    (∀ g k N : ℕ, 1 ≤ g → 1 ≤ k → 1 ≤ N → ∀ H : ℕ → ℕ, IsPLRS (g + k + 1) (fam g k N) H →
      (IsComplete H ↔ (N : ℚ) ≤ M g k)) ∧
    (∀ g k : ℕ, 1 ≤ g → 1 ≤ k →
      IsGreatest {N : ℕ | 1 ≤ N ∧ ∀ H : ℕ → ℕ, IsPLRS (g + k + 1) (fam g k N) H →
        IsComplete H} ⌊M g k⌋₊) ∧
    (∀ g k : ℕ, 1 ≤ g → 1 ≤ k → M g k < M (g + 1) k) ∧
    (∀ g k N : ℕ, 1 ≤ g → 1 ≤ k → 1 ≤ N → ∀ H H' : ℕ → ℕ,
      IsPLRS (g + k + 1) (fam g k N) H → IsPLRS (g + 1 + k + 1) (fam (g + 1) k N) H' →
      IsComplete H → IsComplete H') ∧
    (∀ g k N : ℕ, 1 ≤ g → 1 ≤ k → 1 ≤ N → ∀ H : ℕ → ℕ, IsPLRS (g + k + 1) (fam g k N) H →
      (∀ n, 1 ≤ n → n ≤ 2 * (g + k + 1) - 1 → 0 ≤ brownGap H n) → IsComplete H) ∧
    (∀ g k N : ℕ, 1 ≤ g → 1 ≤ k → 1 ≤ N → ∃ H : ℕ → ℕ, IsPLRS (g + k + 1) (fam g k N) H) ∧
    (∃ (L : ℕ) (c H : ℕ → ℕ), 2 ≤ L ∧ IsPLRS L c H ∧
      (∀ n, 1 ≤ n → n ≤ 2 * L - 1 → 0 ≤ brownGap H n) ∧ ¬ IsComplete H) := by
  sorry

end OMA.S_arxiv_2010_04071_c2
