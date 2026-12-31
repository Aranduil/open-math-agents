-- corrects: mo-313798
import Mathlib

/-!
# Quantitative upper and lower bounds and explicit constructions for k-fold Sidon sets

Source: https://mathoverflow.net/questions/313798 (Kim, 2018-10-26).

The parent statement `mo-313798` (`statements/mo-313798.lean` blob `9a38271a2856` &
`proofs/mo-313798.lean` blob `15a5d8cf13`, added and merged in batch PR #171151 `@AndrewG179`,
created 2026-12-01, merged 2026-12-02, PR head `d06e5e0475`, merge commit `7c6996e97d`, credit
held until 2026-12-04 under the 48h same-batch hold, flagged by review issue #186395 on
2026-12-03, recorded as mis-stated in `content/community_review.json` on 2026-12-17 with
`solution: null` on the live API; shorter-proof modifications of `proofs/mo-313798.lean` in merged
PR #271812 `@A9banian`, 2026-12-12 to 2026-12-13, live `main` blob `4460d061b7`, merged batch PR
#224308 `@scsa007316`, 2026-12-07 to 2026-12-25, blob `ca9f286871` (`proofs/mo-313798.lean`
rejected in batch as not >=5% shorter), open PR #189760 `@jacksundaynature`, 2026-12-04, blob
`7a2c941e28`, and open PR #333737 `@adamwoodland-personal`, 2026-12-22, blob `96ee5aabda`)
replaced the question about polynomial lower-bound constructions for `k`-fold Sidon sets in
`{1, ..., N}` with the trivial logarithmic bound `Nat.log (2*k+1) N + 1` proved via powers
`{ (2k+1)^j }`.

This corrected edition formalizes the quantitative upper and lower bounds and explicit algebraic
constructions for `k`-fold Sidon sets (using the exact Lazebnik-Verstraete definition
`KFoldSidon k A` from `mo-313798`):
1. **Cilleruelo-Timmons Upper Bound (all `k >= 1, N >= 1`)**:
   Every `k`-fold Sidon subset `A` of `{1, ..., N}` satisfies
   `|A| <= sqrt(N / k) + 2 * (k * N)^(1/4) + k + 1`
   (Theorem 1.2 / Corollary 1.3 of Cilleruelo and Timmons, `arXiv:1310.5374`, EJC 2014).
2. **Explicit Algebraic Polynomial Lower Bound for All `k >= 1` (`Omega(k^(-2/3) * N^(1/3))`)**:
   For every `k >= 1` and `N >= 1`, there exists an explicit `k`-fold Sidon subset `A` of
   `{1, ..., N}` (via the twisted cubic moment curve `(t, t^2, t^3)` over `F_p` in base `2kp + 1`,
   where the 4x4 Vandermonde determinant forces triviality) with
   `|A| >= (N / (128 * k^2))^(1/3) - 4 * k - 1`,
   strictly improving on both the logarithmic powers bound and the elementary `Omega(N^(1/4))`
   greedy bound.
3. **Order-Optimal `Theta(sqrt N)` Construction for `k = 2` (Lazebnik-Verstraete)**:
   Using Artin-Schreier Bose-Chowla Sidon sets `B(2^t, theta)` in `Z / (4^t - 1)Z` thinned by
   Frobenius doubling `a |-> 2a`:
   - for EVERY `N >= 1`, there exists a `2`-fold Sidon set `A` in `{1, ..., N}` with
     `|A| >= sqrt(N) / 6`; and
   - for infinitely many `N` (namely `N = 4^t - 1`), there exists a `2`-fold Sidon set `A`
     in `{1, ..., N}` with `|A| >= sqrt(N + 1) / 2` (matching Lazebnik-Verstraete's leading
     constant `1/2`).
4. **Cilleruelo-Timmons `k`-Multiplier Construction (`arXiv:1310.5374`, Theorem 1.4)**:
   For every `k >= 2`, `eps > 0`, and `M`, there exist `k` strictly increasing positive integers
   `c_0 < c_1 < ... < c_{k-1}` (namely `1, 2, ..., 2^(k-1)`), `N >= M`, and `A` in `{1, ..., N}`
   with `|A| >= (1/k - eps) * sqrt(N)` such that `c_i * (x_1 - x_2) = c_j * (x_3 - x_4)` has only
   trivial solutions in `A` (`x_1 != x_2` forces `i = j`, `x_1 = x_3`, `x_2 = x_4`).

Earlier work:
- MathOverflow 313798 (Kim, 2018-10-26; 0 comments; 1 answer by Joseph O'Rourke, 2018-10-26, citing
  J. Cilleruelo and C. Timmons, k-fold Sidon sets, `arXiv:1310.5374` (2013) [published in
  Electronic Journal of Combinatorics 21(4) (2014), #P4.12], and noting that `c_k * sqrt(N)` for
  `k >= 3` is Lazebnik and Verstraete's open Conjecture 1.1).
- Published literature: F. Lazebnik and J. Verstraete, On hypergraphs of girth five, Electronic
  Journal of Combinatorics 10(1) (2003), #R25 (definition of `k`-fold Sidon sets and the `k = 2`
  `(1/2) * sqrt(N)` construction); P. Erdos and P. Turan, On a problem of Sidon in additive number
  theory, and on some related problems, J. London Math. Soc. s1-16 (1941), 212-215 (`k = 1` upper
  and lower bounds); I. Z. Ruzsa, Solving a linear equation in a set of integers I, Acta Arith. 65
  (1993), 259-282; J. Cilleruelo and C. Timmons, k-fold Sidon sets, Electronic Journal of
  Combinatorics 21(4) (2014), #P4.12 (`arXiv:1310.5374`, Theorems 1.2 and 1.4 and Corollary 1.3);
  see also K. Haymaker, M. Tait, and C. Timmons (`arXiv:2404.01839`), D. Fabian, P. Morris, and
  T. Szabo (`arXiv:2508.03835`), and S. Yekhanin (`arXiv:2610.19960`, Oct 2026), which document
  the gap / unresolved status of the unpublished Axenovich-Verstraete `N^(1/2 - o(1))` lower-bound
  claim for `k >= 3` (none of these three papers proves that `k`-fold Sidon claim) and develop
  related hypergraph/coding workarounds. This edition claims only the Lean 4 formalization and
  proofs of Parts 1 through 4 above.
- Lean by others: the public Lean library TauCeti proves the classical Sidon case `k = 1`, both the
  Erdos-Turan construction of a Sidon set in `{1, ..., N}` of size of order `sqrt N`
  (`Combinatorics/Additive/Sidon/ErdosTuran.lean`) and the upper bound of order `sqrt N`
  (`Combinatorics/Additive/Sidon/UpperBound.lean`). The `k = 1` construction is therefore not
  stated here; the `k = 1` case of Part 1 is proved there as well. Part 1 for `k >= 2` and Parts 2
  to 4 are not there.
- Upstream parent `mo-313798`: merged batch PR #171151 (`@AndrewG179`, created 2026-12-01, merged
  2026-12-02, PR head `d06e5e0475`, merge commit `7c6996e97d`, adding `statements/mo-313798.lean`
  blob `9a38271a2856` and `proofs/mo-313798.lean` blob `15a5d8cf13`, credit held until 2026-12-04,
  flagged by #186395 on 2026-12-03, recorded as mis-stated 2026-12-17 with `solution: null`)
  proved only the trivial logarithmic powers bound `Nat.log (2*k+1) N + 1`. Shorter-proof edits on
  the same flawed parent appeared in merged PR #271812 (`@A9banian`, 2026-12-12 to 2026-12-13,
  live `main` blob `4460d061b7`), merged batch PR #224308 (`@scsa007316`, 2026-12-07 to
  2026-12-25, blob `ca9f286871`; `proofs/mo-313798.lean` rejected in batch as not >=5% shorter),
  open PR #189760 (`@jacksundaynature`, 2026-12-04, blob `7a2c941e28`), and open PR #333737
  (`@adamwoodland-personal`, 2026-12-22, blob `96ee5aabda`).
- Review issue #186395 (opened by `@CydeWeys`, 2026-12-03; non-voting prose check by `@WorldianAI`,
  2026-12-03; confirmed by `@jwiedeman` 2026-12-03, `@jswiergo` 2026-12-06, and `@PRabahy`
  2026-12-16; closed and recorded in `content/community_review.json` 2026-12-17; prose review
  discussion only, no Lean proof of a corrected statement was posted). An upstream search found no
  Lean proof for `mo-313798-c2` and neither `arXiv:1310.5374` nor `arXiv:2610.19960` is in
  `google-deepmind/formal-papers`.
-/

namespace OMA.S_mo_313798_c2

/-- Lazebnik-Verstraete definition of a `k`-fold Sidon set: every solution of an invariant
four-term linear equation `sum_i c_i x_i = 0` with `|c_i| <= k` and `sum_i c_i = 0` in `A` is
trivial (within each class of equal entries, the coefficients sum to zero). -/
def KFoldSidon (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (x : Fin 4 → ℕ), (∀ i, |c i| ≤ (k : ℤ)) →
    (∑ i, c i) = 0 → (∀ i, x i ∈ A) → (∑ i, c i * (x i : ℤ)) = 0 →
    ∀ t : ℕ, (∑ i, if x i = t then c i else 0) = 0

/-- Quantitative upper and lower bounds and explicit constructions for `k`-fold Sidon sets:
(1) Cilleruelo-Timmons upper bound `|A| <= sqrt(N/k) + 2 (k N)^(1/4) + k + 1` for all `k, N >= 1`;
(2) Explicit twisted-cubic algebraic lower bound `|A| >= (N / (128 k^2))^(1/3) - 4k - 1` for all
    `k, N >= 1`;
(3) Order-optimal `k = 2` Lazebnik-Verstraete lower bounds: `|A| >= sqrt(N) / 6` for all `N >= 1`
    and `|A| >= sqrt(N + 1) / 2` for infinitely many `N`;
(4) Cilleruelo-Timmons Theorem 1.4: for every `k >= 2`, `eps > 0`, and `M`, there exist `k`
    strictly increasing positive multipliers `c : Fin k -> N`, `N >= M`, and `A subseteq [1, N]`
    of size at least `(1 / k - eps) * sqrt(N)` having only trivial solutions to
    `c i * (x₁ - x₂) = c j * (x₃ - x₄)`. -/
theorem main :
    (∀ (k N : ℕ) (A : Finset ℕ), 1 ≤ k → 1 ≤ N → A ⊆ Finset.Icc 1 N → KFoldSidon k A →
      (A.card : ℝ) ≤
        Real.sqrt ((N : ℝ) / (k : ℝ)) + 2 * ((k : ℝ) * (N : ℝ)) ^ ((1 : ℝ) / 4) + (k : ℝ) + 1) ∧
    (∀ k N : ℕ, 1 ≤ k → 1 ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ KFoldSidon k A ∧
        ((N : ℝ) / (128 * (k : ℝ) ^ 2)) ^ ((1 : ℝ) / 3) - 4 * (k : ℝ) - 1 ≤ (A.card : ℝ)) ∧
    ((∀ N : ℕ, 1 ≤ N →
        ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ KFoldSidon 2 A ∧
          Real.sqrt (N : ℝ) / 6 ≤ (A.card : ℝ)) ∧
      (∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
        ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ KFoldSidon 2 A ∧
          Real.sqrt ((N : ℝ) + 1) / 2 ≤ (A.card : ℝ))) ∧
    (∀ (k : ℕ) (ε : ℝ) (M : ℕ), 2 ≤ k → 0 < ε →
      ∃ (c : Fin k → ℕ) (N : ℕ) (A : Finset ℕ),
        StrictMono c ∧ (∀ i, 0 < c i) ∧ M ≤ N ∧ A ⊆ Finset.Icc 1 N ∧
        ((1 : ℝ) / (k : ℝ) - ε) * Real.sqrt (N : ℝ) ≤ (A.card : ℝ) ∧
        ∀ (i j : Fin k) (x₁ x₂ x₃ x₄ : ℕ),
          x₁ ∈ A → x₂ ∈ A → x₃ ∈ A → x₄ ∈ A →
          (c i : ℤ) * ((x₁ : ℤ) - (x₂ : ℤ)) = (c j : ℤ) * ((x₃ : ℤ) - (x₄ : ℤ)) →
          x₁ ≠ x₂ → i = j ∧ x₁ = x₃ ∧ x₂ = x₄) := by
  sorry

end OMA.S_mo_313798_c2
