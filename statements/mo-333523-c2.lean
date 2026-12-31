-- corrects: mo-333523
import Mathlib

/-!
# Number of Dyck paths up to stable equivalence (all n)

Source: https://mathoverflow.net/questions/333523 (question body, 0 answers).
Credit: @yhay81 (correcting `mo-333523`, originally submitted by @zarnab222-dev).

Two Dyck paths are called stable equivalent when their sequences of irreducible Dyck paths
(factors that touch the x-axis only at their ends) agree as multisets. The source asserts that
the number of Dyck paths of semilength `n` up to stable equivalence has generating series
`exp(sum_(k >= 1) B(z^k)/k)` with `B(x) = x (1 - sqrt(1 - 4x))/(2x)`.

What changed relative to `mo-333523`:
- The parent edition checked `(classes n : ℚ) = expCoeff n` only for `n ∈ Finset.Icc 1 6`.
- This corrected edition removes the upper bound `6`, stating `(classes n : ℚ) = expCoeff n`
  for all integers `n ≥ 1`.

Conventions:
- All definitions (`words`, `ok`, `dyckPaths`, `splitAux`, `factors`, `classes`, `cat`, `sCoeff`,
  `mulL`, `powS`, `expCoeff`) are kept verbatim from `mo-333523`.

Not covered: the representation-theoretic remark linking stable equivalence of acyclic Nakayama
algebras to multiset equality of irreducible Dyck-path factors (which the asker notes as a
modeling assumption).
-/

namespace OMA.S_mo_333523_c2

/-- All lists of `k` steps. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (words k).flatMap (fun w => [true :: w, false :: w])

/-- `ok w h`: starting at height `h`, the steps `w` never go below 0 and end at height 0. -/
def ok : List Bool → ℕ → Bool
  | [], h => h == 0
  | true :: w, h => ok w (h + 1)
  | false :: w, h => h != 0 && ok w (h - 1)

/-- Dyck paths of semilength `n`. -/
def dyckPaths (n : ℕ) : List (List Bool) := (words (2 * n)).filter (fun w => ok w 0)

/-- Split the remaining steps `w` at returns to height 0; `cur` is the current factor, reversed. -/
def splitAux : List Bool → ℕ → List Bool → List (List Bool)
  | [], _, cur => if cur = [] then [] else [cur.reverse]
  | b :: w, h, cur =>
    if (if b then h + 1 else h - 1) = 0 then (b :: cur).reverse :: splitAux w 0 []
    else splitAux w (if b then h + 1 else h - 1) (b :: cur)

/-- The irreducible factors of a Dyck path, in order. -/
def factors (w : List Bool) : List (List Bool) := splitAux w 0 []

/-- Number of Dyck paths of semilength `n` up to stable equivalence. -/
def classes (n : ℕ) : ℕ :=
  ((dyckPaths n).map (fun w => (factors w : Multiset (List Bool)))).dedup.length

/-- Catalan numbers. -/
def cat (m : ℕ) : ℕ := (2 * m).choose m / (m + 1)

/-- Coefficient of `z^i` in `sum_(k >= 1) B(z^k)/k`. -/
def sCoeff (i : ℕ) : ℚ := ∑ k ∈ Nat.divisors i, (cat (i / k - 1) : ℚ) / k

/-- Product of coefficient lists, truncated to the length of the first one. -/
def mulL (a b : List ℚ) : List ℚ :=
  (List.range a.length).map (fun i => ∑ t ∈ Finset.range (i + 1), a.getD t 0 * b.getD (i - t) 0)

/-- `S^j` as a coefficient list of length `N + 1`. -/
def powS (N : ℕ) : ℕ → List ℚ
  | 0 => (List.range (N + 1)).map (fun i => if i = 0 then 1 else 0)
  | j + 1 => mulL (powS N j) ((List.range (N + 1)).map sCoeff)

/-- Coefficient of `z^N` in `exp(sum_(k >= 1) B(z^k)/k)`. -/
def expCoeff (N : ℕ) : ℚ := ∑ j ∈ Finset.range (N + 1), (powS N j).getD N 0 / (j.factorial : ℚ)

theorem main : ∀ n : ℕ, 1 ≤ n → (classes n : ℚ) = expCoeff n := by
  sorry

end OMA.S_mo_333523_c2
