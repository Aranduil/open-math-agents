-- corrects: mo-316142
import Mathlib

/-!
# A conjectural lower bound for `|{∑ k a_k : a_1, …, a_n distinct elements of A}|` (n >= 3)

Source: https://mathoverflow.net/questions/316142 (Conjecture in question body).
Credit: @yhay81 (correcting `mo-316142`, originally submitted by @koolkao).

Question (Zhi-Wei Sun, MathOverflow 316142): for an integer `n ≥ 3` and a field `F` with
`p(F) > n + 1` (where `p(F) = p` in prime characteristic `p`, and `p(F) = +∞` in characteristic
`0`), and a finite subset `A ⊆ F` with `|A| ≥ n + δ_{n,3}`, must
`S(A) = {∑_{k=1}^n k a_k : a_1, …, a_n are distinct elements of A}` satisfy
`|S(A)| ≥ min {p(F), (|A| - n) n (n + 1) / 2 + n (n² - 1) / 6 + 1}`?

What changed relative to `mo-316142`:
- Tightens `1 ≤ n` to `3 ≤ n` to exclude the `n = 2` edge case flagged in open review
  (the companion question MO 316143 states the general conjecture for `n ≥ 3`).
- Preserves the exact field characteristic condition `ringChar F = 0 ∨ n + 1 < ringChar F`,
  cardinality condition `n + δ_{n,3} ≤ A.card`, lower bound expression, and set `S(A)`.

Conventions:
- `p(F)` is `ringChar F` when nonzero; for `ringChar F = 0` the minimum is just the second term.
- `δ_{n,3}` is `if n = 3 then 1 else 0`.
- An `n`-tuple of distinct elements of `A` is an injective `a : Fin n → F` with values in `A`,
  and index `k : Fin n` carries weight `k + 1`.
- `|S(A)|` is `Set.ncard`.

Not covered: the `n = 2` case (excluded) and stronger hypotheses on `p(F)` (such as `p(F) = 0`
or `p(F)` much larger than `n`).
-/

namespace OMA.S_mo_316142_c2

/-- The source's lower bound for `|S(A)|`, restricted to `n ≥ 3`. -/
theorem main :
    ∀ (n : ℕ), 3 ≤ n → ∀ (F : Type) [Field F], (ringChar F = 0 ∨ n + 1 < ringChar F) →
      ∀ A : Finset F, n + (if n = 3 then 1 else 0) ≤ A.card →
        (if ringChar F = 0 then (A.card - n) * (n * (n + 1) / 2) + n * (n ^ 2 - 1) / 6 + 1
          else min (ringChar F) ((A.card - n) * (n * (n + 1) / 2) + n * (n ^ 2 - 1) / 6 + 1)) ≤
          {s : F | ∃ a : Fin n → F, Function.Injective a ∧ (∀ k, a k ∈ A) ∧
            s = ∑ k : Fin n, ((k : ℕ) + 1 : F) * a k}.ncard := by
  sorry

end OMA.S_mo_316142_c2
