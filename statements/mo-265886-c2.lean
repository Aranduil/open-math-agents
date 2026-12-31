-- corrects: mo-265886
import Mathlib

/-!
# Integer points in the intersection of two real bidiagonal row spaces

Source: https://mathoverflow.net/questions/265886/is-this-set-empty
(Turbo, Is this set empty?, MathOverflow 265886).

The matrices have `m = n - 1` rows and `m + 1 = n` columns with integer entries
`c, d` and `e, f`, full row rank over `ℝ`, pairwise coprimality
`gcd(c_i, d_i) = gcd(e_i, f_i) = 1`, and overall coprimality
`gcd(∏ c_i d_i, ∏ e_i f_i) = 1`. The question asks whether every nonzero integer
vector `v` in the intersection of their real row spaces has some coordinate with
`|v_i| > T^2` when `|c_i|, |d_i| > T` and `|e_i|, |f_i| > T^2`.

What changed from `mo-265886`:
- Restricted to `2 ≤ m` (i.e. `n ≥ 3`, the nontrivial case where the intersection
  contains nonzero integer vectors) and replaced the free real `T` (which allowed
  the flagged `T = -1` loophole) by `∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ...`,
  so the claim requires the bound for all sufficiently large positive `T`
  (even allowing `T₀` to depend on `m`).

Conventions:
- `bidiagonalRows` matches the parent `mo-265886` definition verbatim.
- Full row rank over `ℝ` is modeled by `LinearIndependent ℝ (bidiagonalRows ...)`.
- `ℝ^n` is modeled as `Fin (m + 1) → ℝ`.

Not covered:
- A disproof of this statement still rules out the stronger universal versions
  with `0 < T` or `1 ≤ T` and with `T₀` uniform in `m`. It does not assume
  distinctness of entries across different rows (for example `c_1 = d_2`), which
  is not required by the MathOverflow question.
-/

namespace OMA.S_mo_265886_c2

/-- The real rows of the integer matrix with diagonal entries `c` and
superdiagonal entries `-d`. -/
def bidiagonalRows {m : ℕ} (c d : Fin m → ℤ) : Fin m → Fin (m + 1) → ℝ :=
  fun i j => if j.val = i.val then (c i : ℝ)
             else if j.val = i.val + 1 then -(d i : ℝ)
             else 0

theorem main : ∀ (m : ℕ), 2 ≤ m → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (T : ℝ), T₀ ≤ T →
    ∀ (c d e f : Fin m → ℤ),
      LinearIndependent ℝ (bidiagonalRows c d) →
      LinearIndependent ℝ (bidiagonalRows e f) →
      (∀ i, T < |(c i : ℝ)| ∧ T < |(d i : ℝ)| ∧
        T ^ 2 < |(e i : ℝ)| ∧ T ^ 2 < |(f i : ℝ)|) →
      (∀ i, Int.gcd (c i) (d i) = 1 ∧ Int.gcd (e i) (f i) = 1) →
      Int.gcd (∏ i, c i * d i) (∏ i, e i * f i) = 1 →
      ∀ v : Fin (m + 1) → ℤ, v ≠ 0 →
      (fun i => (v i : ℝ)) ∈ Submodule.span ℝ (Set.range (bidiagonalRows c d)) →
      (fun i => (v i : ℝ)) ∈ Submodule.span ℝ (Set.range (bidiagonalRows e f)) →
      ∃ i, T ^ 2 < |(v i : ℝ)| := by
  sorry

end OMA.S_mo_265886_c2
