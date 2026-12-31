-- corrects: mo-139299
import Mathlib

/-!
# Equal-coordinate maximum of complete homogeneous symmetric polynomials on the sphere

Source: https://mathoverflow.net/questions/139299
Formalization: original parent statement (`n = 2, m = 2` case) by @Genbox (gpt-6.2).
Credit: @yhay81

The question asks for which pairs of integers `(n, m)` the maximum of
`h_m(x) = ∑_{i_1 + ... + i_n = m} ∏_{k=1}^n x_k^{i_k}`
over the unit sphere `‖x‖ = 1` in `ℝ^n` is attained at equal coordinates
`x_1 = ... = x_n = 1 / √n`.

The parent statement formalized only the single case `n = 2, m = 2`.
This corrected edition states:
1. The parent `n = 2, m = 2` statement verbatim.
2. The complete classification for `n = 2` (for all `m : ℕ`): `isEqualMax 2 m ↔ m ≤ 4`
   (including the rational witness `(4/5, 3/5)` at `m = 5` and comparison with `(1, 0)` for `m ≥ 6`).
3. For every `n ≥ 1` and every `m ≤ 4`: `isEqualMax n m`.
4. For every `n ≥ 2` and every `m : ℕ` with `(n + m - 1).choose m ^ 2 < n ^ m`: `¬ isEqualMax n m`
   (strictly beaten by the standard basis vector `e_1`).
5. For every `n ≥ 2` and every `m ≥ 2 * n + 2`: `¬ isEqualMax n m`, hence
   `{m : ℕ | isEqualMax n m}` is finite for every `n ≥ 2`.

Not covered: the exact maximum threshold `m_0(n)` for general `n ≥ 3` (which satisfies
`4 ≤ m_0(n) ≤ 2 * n + 1`).
-/

namespace OMA.S_mo_139299_c2

/-- Exponent tuples `i : Fin n → ℕ` summing to `m`. -/
def exps (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (m + 1)).filter (fun α => ∑ k, α k = m)

/-- The complete homogeneous symmetric polynomial `h_m(x_1, ..., x_n)`. -/
def hPoly (n m : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ α ∈ exps n m, ∏ k : Fin n, (x k) ^ (α k)

/-- Whether the maximum of `h_m` on the Euclidean unit sphere is attained at `(1/√n, ..., 1/√n)`. -/
def isEqualMax (n m : ℕ) : Prop :=
  ∀ x : Fin n → ℝ, ∑ k, (x k) ^ 2 = 1 →
    hPoly n m x ≤ hPoly n m (fun _ => 1 / Real.sqrt n)

theorem main :
    (∃ t : ℝ, t ^ 2 + t ^ 2 = 1 ∧
      ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
        x ^ 2 + x * y + y ^ 2 ≤ t ^ 2 + t * t + t ^ 2) ∧
    (∀ m : ℕ, isEqualMax 2 m ↔ m ≤ 4) ∧
    (∀ n m : ℕ, 1 ≤ n → m ≤ 4 → isEqualMax n m) ∧
    (∀ n m : ℕ, 2 ≤ n → (n + m - 1).choose m ^ 2 < n ^ m → ¬ isEqualMax n m) ∧
    (∀ n m : ℕ, 2 ≤ n → 2 * n + 2 ≤ m → ¬ isEqualMax n m) ∧
    (∀ n : ℕ, 2 ≤ n → Set.Finite {m : ℕ | isEqualMax n m}) := by
  sorry

end OMA.S_mo_139299_c2
