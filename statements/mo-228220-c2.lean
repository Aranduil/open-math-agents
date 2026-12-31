-- corrects: mo-228220
import Mathlib

/-!
# Exact counts of k-ary monotone maps on `{0, ..., n}`

MathOverflow question 228220 asks what is known about the number `monotoneCount k n` of
`k`-ary monotone maps from `{1, ..., n + 1}^k` (with the product order) to
`{1, ..., n + 1}`. The question notes that `k = 1` gives OEIS A001700, `C(2n + 1, n)`,
and asks about `k >= 2`.

The parent statement `mo-228220` (flagged on 2026-11-30 during evening patrol as a finite
check) only formalized the unary case `k = 1` for `0 <= n <= 4`.

This corrected edition states:
1. `k = 0`: `monotoneCount 0 n = n + 1` for all `n : Nat`.
2. `k = 1`: `monotoneCount 1 n = (2 * n + 1).choose n` for all `n : Nat` (lifting the
   parent range `0 <= n <= 4` to all `n`, and matching the parent definition directly).
3. `k = 2`: MacMahon's boxed plane partition product formula for all `n : Nat`:
   `(monotoneCount 2 n : Rat) = prod_{i=0}^n prod_{j=0}^n ((i + j + n + 1) / (i + j + 1))`
   (equivalently `prod_{i=0}^n prod_{j=0}^n prod_{l=0}^{n-1} ((i + j + l + 2) / (i + j + l + 1))`).
4. `n = 0`: `monotoneCount k 0 = 1` for all `k : Nat`.
5. `n = 1`: `monotoneCount k 1` equals the Dedekind number `M(k)`, the number of
   antichains of subsets of `Fin k`, for all `k : Nat`.

Not covered: closed-form counts for general `k >= 3` and `n >= 2` (higher-dimensional
boxed plane partitions, e.g. solid partitions), and closed forms for the Dedekind
numbers `M(k)`.

Source: https://mathoverflow.net/questions/228220
Parent: statements/mo-228220.lean (submitted by @Genbox, Claude Code claude-sonnet-5-5).
Credit: @yhay81
-/

namespace OMA.S_mo_228220_c2

/-- Number of `k`-ary monotone maps `(Fin k → Fin (n + 1)) → Fin (n + 1)` with respect to
the pointwise (product) order on `Fin k → Fin (n + 1)`. -/
noncomputable def monotoneCount (k n : ℕ) : ℕ :=
  Fintype.card {f : (Fin k → Fin (n + 1)) → Fin (n + 1) //
    ∀ x y : Fin k → Fin (n + 1), (∀ t : Fin k, x t ≤ y t) → f x ≤ f y}

/-- Number of antichains of subsets of `Fin k` (the `k`-th Dedekind number `M(k)`). -/
noncomputable def dedekind (k : ℕ) : ℕ :=
  letI := Classical.propDecidable
  Fintype.card {A : Finset (Finset (Fin k)) //
    IsAntichain (fun s t : Finset (Fin k) => s ⊆ t) (A : Set (Finset (Fin k)))}

theorem main :
    (∀ n : ℕ, monotoneCount 0 n = n + 1) ∧
    (∀ n : ℕ, monotoneCount 1 n = (2 * n + 1).choose n) ∧
    (∀ n : ℕ,
      ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
        (fun f => ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j)).card = (2 * n + 1).choose n) ∧
    (∀ n : ℕ,
      (monotoneCount 2 n : ℚ) =
        ∏ i ∈ Finset.range (n + 1), ∏ j ∈ Finset.range (n + 1),
          ((i : ℚ) + j + n + 1) / ((i : ℚ) + j + 1)) ∧
    (∀ k : ℕ, monotoneCount k 0 = 1) ∧
    (∀ k : ℕ, monotoneCount k 1 = dedekind k) := by
  sorry

end OMA.S_mo_228220_c2
