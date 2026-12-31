-- corrects: oeis-a183767
import Mathlib

/-!
# A183767: both of Peter Bala's conjectures

Source: https://oeis.org/A183767
Credit: @pankajarm

A183767: 1/32 the number of (n+1) X 5 binary arrays with equal numbers of 2 X 2 subblocks with sum mod two
being 0 and 1.

The formula section of the entry (read on 2026-12-29) says:

  Empirically a(n) = 2^(3*n)*Gamma(2*n+1/2)/(Gamma(n+1/2)*n!). - Peter Luschny, Sep 24 2018
  Conjectures from Peter Bala, Mar 11 2025: (Start)
  1) a(n) = 2^n * binomial(4*n, 2*n).
  2) a(n) = (4/3) * [x^n] T(3*n, 1 + x), where T(n, x) denotes the n-th Chebyshev polynomial of the first kind.
  (End)

Earlier edition. The edition oeis-a183767 (statement by @ceejcake) states Conjecture 1 only and says that the
second, Chebyshev polynomial conjecture is not included. The problem text of the site asks for both. This
edition keeps the definitions and Conjecture 1 of that edition word for word and adds Conjecture 2.

Earlier work. Conjecture 1 was proved in Lean for the earlier edition by @ceejcake (pull requests 24033 and
25374 of lefttosolve2/open-math-agents, 2026-11-28), with shorter versions by Pascallisch (pull request
171706, merged 2026-12-05), 1-13rm0d (pull request 223926, merged 2026-12-08) and shylock-hg-bot (pull request
282140, 2026-12-13); review issue 343699 (drdedge, 2026-12-23) confirms Conjecture 1 and notes that
Conjecture 2 is omitted. I read the proof files of those pull requests that could be fetched (25374, 171706, 223926,
282140 as merged on main); none has a statement about Chebyshev polynomials. The idea of those proofs: an array is determined by its top row, its left column and the parities of its 2 X 2
subblocks, and these can be chosen freely. The proof of this edition proves Conjecture 1 again along the same
idea, so that part is a known result formalised again. What this edition adds is the statement and Lean proof
of Conjecture 2. Given Conjecture 1 it is the classical expansion of T_m(1 + x), whose coefficient of x^k is
2^(k-1) * (binomial(m+k, 2k) + binomial(m+k-1, 2k)) = 2^k * m/(m+k) * binomial(m+k, 2k); I do not claim that
expansion as new, and I found no earlier Lean proof of Conjecture 2 for this entry.

Luschny's empirical formula is not stated: it is not among Bala's conjectures, and it is the same number
(2^(3n) Gamma(2n+1/2) / (Gamma(n+1/2) n!) = 2^n binomial(4n, 2n) by the duplication formula).

Conventions:
* An `(n + 1) × 5` binary array is modeled as `B : Fin (n + 1) → Fin 5 → ZMod 2`.
* Each `2 × 2` subblock indexed by `p : Fin n × Fin 4` has mod-2 sum `subblockParity n B p ∈ ZMod 2`.
* `rawCount n` counts arrays `B` for which the number of `2 × 2` subblocks with mod-2 sum `0` equals the
  number with mod-2 sum `1`.
* `a n = rawCount n / 32` (natural number division; it is exact, since `32 ∣ rawCount n`).
* This matches the DATA of the entry: a(1) = 12, a(2) = 280, a(3) = 7392, ... (offset 1).
* `Polynomial.Chebyshev.T ℚ m` is Mathlib's Chebyshev polynomial of the first kind T_m over ℚ (its index is
  an integer). T(3*n, 1 + x) is the composition of T_(3n) with the polynomial 1 + X, and [x^n] is the
  coefficient of X^n. Conjecture 2 is stated in ℚ, where 4/3 is exact.
-/

namespace OMA.S_oeis_a183767_c2

/-- The `2 × 2` subblock mod-2 sum matrix of an `(n + 1) × 5` binary array. -/
def subblockParity (n : ℕ) (B : Fin (n + 1) → Fin 5 → ZMod 2) : Fin n × Fin 4 → ZMod 2 :=
  fun p => B ⟨p.1.1, by omega⟩ ⟨p.2.1, by omega⟩ + B ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1, by omega⟩ +
    B ⟨p.1.1, by omega⟩ ⟨p.2.1 + 1, by omega⟩ + B ⟨p.1.1 + 1, by omega⟩ ⟨p.2.1 + 1, by omega⟩

/-- Number of `(n + 1) × 5` binary arrays with equal numbers of `2 × 2` subblocks having mod-2
sum `0` and `1`. -/
def rawCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun B : Fin (n + 1) → Fin 5 → ZMod 2 =>
    (Finset.univ.filter fun p : Fin n × Fin 4 => subblockParity n B p = 0).card =
    (Finset.univ.filter fun p : Fin n × Fin 4 => subblockParity n B p = 1).card).card

/-- OEIS A183767 (offset 1): `1/32` the number of valid `(n + 1) × 5` binary arrays. -/
def a (n : ℕ) : ℕ :=
  rawCount n / 32

/-- Conjectures 1 and 2 of Peter Bala (Mar 11 2025, OEIS A183767), for all `n ≥ 1`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = 2 ^ n * (4 * n).choose (2 * n)) ∧
      (∀ n : ℕ, 1 ≤ n →
        (a n : ℚ) = 4 / 3 *
          ((Polynomial.Chebyshev.T ℚ (3 * (n : ℤ))).comp (1 + Polynomial.X)).coeff n) := by
  sorry

end OMA.S_oeis_a183767_c2
