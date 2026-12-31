-- corrects: mo-78829
import Mathlib

/-!
# Smallest size for an incomplete tournament with property S_k

Source: https://mathoverflow.net/questions/78829
Credit: @pankajarm

What the source asks. A relation `R` on `X = {1, ..., n}` is asymmetric if `(x, y) ∈ R` implies `(y, x) ∉ R`, and it has
property `S_k` if for any `k` elements `x_1, ..., x_k` of `X` there is `y ∈ X` with `x_1 R y, ..., x_k R y`. `f(k, n)` is
the smallest cardinality of an asymmetric relation on `X` with property `S_k`, when one exists. Which bounds hold for
`f(k, n)` when `k > 1`?

What the theorem states. For every `k ≥ 1` (so in particular for every `k > 1`):

1. Existence. For every `n ≥ k^2 * 2^(k+1)` an asymmetric relation with property `S_k` exists on `n` points
   (Erdos's counting argument, with an explicit threshold), and if one exists on `n ≥ 1` points then
   `(k + 2) * 2^k ≤ 2 * (n + 1)`, that is `n ≥ (k + 2) * 2^(k-1) - 1`.
2. Bounds. For every `n ≥ 1` for which such a relation exists, `f(k, n)` is an attained minimum and
   `((k + 2) * 2^(k-2) - 1) * n ≤ f(k, n) < k^2 * 2^k * n`.
   (The lower bound is written without subtraction or negative powers as `(k + 2) * 2^k * n ≤ 4 * (f(k, n) + n)`.)
   So for fixed `k` the order of magnitude is exactly linear in `n`, with explicit constants whose quotient is only
   of order `k`, and the bounds are not only asymptotic but hold for all `n` for which `f(k, n)` is defined.
3. Sharper upper bound from any example. If an asymmetric relation with `S_k` exists on `m ≥ 1` points, then one exists
   on `n` points for every `n ≥ m`, and `f(k, n) ≤ (m - 1) / 2 * n` (written `2 * f(k, n) + n ≤ m * n`).
4. Exact values for small `k`. For `n ≥ 1`: `f(1, n)` is defined iff `n ≥ 3`, and then `f(1, n) = n` (the case known to
   the source); `f(2, n)` is defined iff `n ≥ 7`, and then `f(2, n) = 3 * n`; `f(3, n)` is defined iff `n ≥ 19`, and then
   `f(3, n) = 9 * n`. So the general lower bound is attained for `k = 2` and `k = 3`, for every admissible `n`.
5. Convention check. The elements `x_1, ..., x_k` are given by an arbitrary map `Fin k → Fin n`, so repetitions are
   allowed, as in the source, which does not ask for distinct elements. For `n ≥ k` this is equivalent to the
   version that quantifies over the `k`-element subsets of `X`, so for fixed `k` and large `n` nothing depends on it.

Defect of the former edition. It proved only that an asymmetric relation on three points in which every point has an
out-neighbour has at least three pairs, with equality possible: the single value `f(1, 3) = 3`. The question is
about `k > 1` and all large `n`, and the case `k = 1` is stated in the source as known.

Conventions. `X` is `Fin n`. `f k n` is an infimum of a set of natural numbers, which would be `0` for an empty set;
every assertion about `f k n` below is made only for `n` at which the set is proved, or assumed, to be non-empty, and part 2
says that the value is a member of the set and its least element. The source's side remark that the optimal relations for
`k = 1` are the cycles is not part of the theorem: for `n ≥ 4` there are others, such as `1 → 2 → 3 → 1` together with
`4 → 1` on four points, while the value `f(1, n) = n` is right and is proved here. The case `n = 0` (empty `X`, where `S_k` is vacuous)
is excluded by `1 ≤ n`.

Earlier work. The results of parts 2 and 4 are not new. Dev Pratap Singh published them in
writing first, on 4 December 2026 (github.com/DevSingh05/math, file mo-78829/README.md, commit
bd03b54, with Codex; no Lean): the out-degree bound (k + 2) 2^(k-2) - 1 by doubling the counts
of common successors, the upper bound by cloning a vertex of least out-degree, and f(2, n) = 3 n
for n >= 7 and f(3, n) = 9 n for n >= 19 from the quadratic-residue tournaments on 7 and 19
points. Those tournaments, and 7 and 19 as the least orders of tournaments with S_2 and S_3,
are classical: G. Szekeres and E. Szekeres, Math. Gaz. 49 (1965) (the doubling bound), and
R. L. Graham and J. H. Spencer, Canad. Math. Bull. 14 (1971) (the Paley tournaments QR7 and
QR19). On the source page Gerhard Paseman commented on 23 October 2011 that f(2, n) <= 4 n for
n > 8 might hold. This edition claims only its Lean proof.
Earlier work. PythonProgrammer77 (with Codex) posted a written answer to this question on 2026-12-27,
before this edition was written, so that answer came first
(github.com/PythonProgrammer77/open-math-agents/blob/c96aeead5763/research/LTS-2026-12-27-ThreeHundred/notes/mo-78829.md).
The answer gives the following. F(k, n) grows linearly in n for each fixed k: the lower bound kn and
an upper bound from a fixed random tournament core. It has no Lean proof; this edition claims only
its Lean proof.
abney8127-collab posted a corrected statement with a proof outline in upstream issue 160176 on
2026-12-29 at 23:47 UTC: f(k, n) = n d + C for all large n, with 2^k - 1 <= d <= (k^2 + 1) 2^(k^2 + 1).
They write that they have a Lean proof but have not posted it. The proof of this edition was written
earlier that day (17:54 UTC); it proves explicit bounds for every admissible n and the exact
values f(2, n) = 3 n and f(3, n) = 9 n in Lean.
-/

namespace OMA.S_mo_78829_c2

/-- `R` is asymmetric: `(x, y) ∈ R` implies `(y, x) ∉ R`. -/
def Asymm {n : ℕ} (R : Finset (Fin n × Fin n)) : Prop :=
  ∀ x y : Fin n, (x, y) ∈ R → (y, x) ∉ R

/-- Property `S_k`: for all `x_1, ..., x_k` in `X` there is `y` in `X` with `x_i R y` for every `i`. -/
def HasS (k : ℕ) {n : ℕ} (R : Finset (Fin n × Fin n)) : Prop :=
  ∀ x : Fin k → Fin n, ∃ y : Fin n, ∀ i : Fin k, (x i, y) ∈ R

/-- The set of sizes of asymmetric relations on `n` points with property `S_k`. -/
def sizes (k n : ℕ) : Set ℕ :=
  {s | ∃ R : Finset (Fin n × Fin n), Asymm R ∧ HasS k R ∧ R.card = s}

/-- `f(k, n)`, the smallest size of an asymmetric relation on `n` points with property `S_k`
(meaningful when `(sizes k n).Nonempty`). -/
noncomputable def f (k n : ℕ) : ℕ := sInf (sizes k n)

theorem main :
    (∀ k : ℕ, 1 ≤ k →
      -- existence for all large `n`, and a necessary condition
      (∀ n : ℕ, k ^ 2 * 2 ^ (k + 1) ≤ n → (sizes k n).Nonempty) ∧
      (∀ n : ℕ, 1 ≤ n → (sizes k n).Nonempty → (k + 2) * 2 ^ k ≤ 2 * (n + 1)) ∧
      -- `f k n` is a minimum, with linear lower and upper bounds
      (∀ n : ℕ, 1 ≤ n → (sizes k n).Nonempty →
        IsLeast (sizes k n) (f k n) ∧
        (k + 2) * 2 ^ k * n ≤ 4 * (f k n + n) ∧
        f k n < k ^ 2 * 2 ^ k * n) ∧
      -- the upper bound obtained from any one example on `m` points
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → (sizes k m).Nonempty →
        (sizes k n).Nonempty ∧ 2 * f k n + n ≤ m * n) ∧
      -- repeated elements in `S_k` do not matter once `n ≥ k`
      (∀ n : ℕ, k ≤ n → ∀ R : Finset (Fin n × Fin n),
        HasS k R ↔ ∀ s : Finset (Fin n), s.card = k → ∃ y : Fin n, ∀ x ∈ s, (x, y) ∈ R)) ∧
    -- exact values for `k = 1, 2, 3`
    (∀ n : ℕ, 1 ≤ n →
      ((sizes 1 n).Nonempty ↔ 3 ≤ n) ∧ (3 ≤ n → f 1 n = n) ∧
      ((sizes 2 n).Nonempty ↔ 7 ≤ n) ∧ (7 ≤ n → f 2 n = 3 * n) ∧
      ((sizes 3 n).Nonempty ↔ 19 ≤ n) ∧ (19 ≤ n → f 3 n = 9 * n)) := by
  sorry

end OMA.S_mo_78829_c2
