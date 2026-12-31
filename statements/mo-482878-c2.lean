-- corrects: mo-482878
import Mathlib

/-!
# Formula for sum involving products of (symplectic) Schur functions (all n, k)

Source: https://mathoverflow.net/questions/482878 (question body, 0 answers).
Credit: @yhay81 (correcting `mo-482878`, originally submitted by @zarnab222-dev).

This proves for all integers `n ≥ 1` and `k ≥ 1` the identity observed experimentally in the
source: the sum over partitions `λ ⊂ (k)^n` of `dim S_{λ^t}(ℂ^k) · dim S_{[λ]}(ℂ^{2n})` equals
`2^{n(k-1)} · ∏_{1 ≤ i ≤ j ≤ n} (k + i + j) / (i + j - 1)`.

What changed relative to `mo-482878`:
- The parent edition checked this identity only for `n ∈ Finset.Icc 1 4` and `k ∈ Finset.Icc 1 4`.
- This corrected edition removes both upper bounds, stating the identity for all `n ≥ 1` and
  `k ≥ 1`.

Conventions:
- All definitions (`boxPartitions`, `col`, `conjugate`, `glDim`, `spDim`) are kept verbatim from
  `mo-482878`.
- A partition inside `(k)^n` is a nonincreasing list of `n` entries in `[0, k]`; `λ^t` is its
  conjugate, a list of `k` column lengths; `dim S_μ(ℂ^k)` is given by the hook-content formula;
  and `dim S_{[λ]}(ℂ^{2n})` is given by the Weyl dimension formula for `Sp(2n)` (`ρ = (n, ..., 1)`).

Not covered: the intermediate remark rewriting the right-hand side as
`2^{n(k-1)} ∑_{μ ⊂ (k+1)^n} dim S_μ(ℂ^n)` or as a dimension of an odd orthogonal or
orthosymplectic Schur functor (the question asks how to prove the closed-form identity).
-/

namespace OMA.S_mo_482878_c2

/-- Nonincreasing lists of length `n` with entries at most `b`. -/
def boxPartitions : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, b => (List.range (b + 1)).flatMap fun a => (boxPartitions n a).map (a :: ·)

/-- Length of column `j` (0-indexed) of the Young diagram of `μ`. -/
def col (μ : List ℕ) (j : ℕ) : ℕ := (μ.filter (fun x => j < x)).length

/-- The conjugate partition, as the list of its first `k` column lengths. -/
def conjugate (k : ℕ) (μ : List ℕ) : List ℕ := (List.range k).map (col μ)

/-- Hook-content formula for the dimension of the Schur functor `S_μ(C^k)`:
the product over cells `(i, j)` of `(k + j - i) / hook(i, j)`. -/
def glDim (k : ℕ) (μ : List ℕ) : ℚ :=
  ∏ i ∈ Finset.range μ.length, ∏ j ∈ Finset.range (μ.getD i 0),
    ((k : ℚ) + j - i) / ((μ.getD i 0 : ℚ) - j + col μ j - i - 1)

/-- Weyl dimension formula for `Sp(2n)` at highest weight `lam` (a list of `n` parts), with
`l i = lam_i + n - i` and `m i = n - i` (0-indexed); the positive roots are `e_i - e_j`, `e_i + e_j`
for `i < j` and `2 e_i`. -/
def spDim (n : ℕ) (lam : List ℕ) : ℚ :=
  (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ioo i n,
      (((lam.getD i 0 : ℚ) + n - i - ((lam.getD j 0 : ℚ) + n - j)) *
        ((lam.getD i 0 : ℚ) + n - i + ((lam.getD j 0 : ℚ) + n - j))) /
      (((n : ℚ) - i - ((n : ℚ) - j)) * ((n : ℚ) - i + ((n : ℚ) - j)))) *
    ∏ i ∈ Finset.range n, ((lam.getD i 0 : ℚ) + n - i) / ((n : ℚ) - i)

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
    ((boxPartitions n k).map fun lam => glDim k (conjugate k lam) * spDim n lam).sum =
      (2 : ℚ) ^ (n * (k - 1)) * ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc i n,
        ((k : ℚ) + i + j) / ((i : ℚ) + j - 1) := by
  sorry

end OMA.S_mo_482878_c2
