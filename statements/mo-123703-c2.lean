-- corrects: mo-123703
import Mathlib

/-!
# Small dimensions of Specht modules of `S_n` for all `n ≥ 9` (corrected edition)

Source: https://mathoverflow.net/questions/123703
Credit: @yhay81

Correction of `mo-123703` (originally submitted by @Genbox): the original statement checked the
uniqueness characterization of Specht module dimensions `C(n - 1, 2) - 1` and `C(n - 1, 2)` only
for the finite range `9 ≤ n ≤ 12`. This corrected edition generalizes the exact same statement to
every integer `n ≥ 9`, reusing `colLen`, `hookProd`, `dim`, and `IsPart` verbatim from
`mo-123703`.

Conventions:
* A partition of `n` is a list of positive natural numbers in weakly decreasing order summing to
  `n` (`IsPart n l`).
* `dim l = l.sum ! / hookProd l` is the dimension `f^l` of the Specht module `S^l` via the
  hook-length formula (taken as the definition, as in `mo-123703`).
* For `n ≥ 9`, the only partitions with `dim l = C(n - 1, 2) - 1` are `[n - 2, 2]` and
  `[2, 2] ++ List.replicate (n - 4) 1`, and the only partitions with `dim l = C(n - 1, 2)` are
  `[n - 2, 1, 1]` and `[3] ++ List.replicate (n - 3) 1`.
-/

namespace OMA.S_mo_123703_c2

/-- Number of parts of `l` that are larger than `j` (the length of the `j`-th column). -/
def colLen (l : List ℕ) (j : ℕ) : ℕ := (l.filter (fun x => j < x)).length

/-- Product of the hook lengths of the Young diagram with row lengths `l`. -/
def hookProd (l : List ℕ) : ℕ :=
  ((List.range l.length).map (fun i =>
    ((List.range (l.getD i 0)).map (fun j => (l.getD i 0 - j) + colLen l j - i - 1)).prod)).prod

/-- The hook length formula for `f^l`, the dimension of the Specht module. -/
def dim (l : List ℕ) : ℕ := (l.sum).factorial / hookProd l

/-- `l` is a partition of `n`: positive parts in weakly decreasing order, with sum `n`. -/
def IsPart (n : ℕ) (l : List ℕ) : Prop :=
  (∀ x ∈ l, 0 < x) ∧ l.Pairwise (· ≥ ·) ∧ l.sum = n

theorem main :
    ∀ n : ℕ, 9 ≤ n → ∀ l : List ℕ, IsPart n l →
      ((dim l = (n - 1).choose 2 - 1 ↔ (l = [n - 2, 2] ∨ l = [2, 2] ++ List.replicate (n - 4) 1)) ∧
       (dim l = (n - 1).choose 2 ↔ (l = [n - 2, 1, 1] ∨ l = [3] ++ List.replicate (n - 3) 1))) := by
  sorry

end OMA.S_mo_123703_c2
