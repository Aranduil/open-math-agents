-- corrects: mo-160467
import Mathlib

/-!
# MathOverflow 160467: shifted Vandermonde determinant nonvanishing criteria

Source: https://mathoverflow.net/questions/160467 (question and comments)
Formalization: corrected edition of mo-160467 (originally AI-generated with Claude Code,
model claude-sonnet-5-5, submitted by @Genbox).
Credit: @yhay81

For a quadratic polynomial `P(x) = a x^2 + b x + c` with nonzero roots `α, β ∈ ℂ`, the question
defines condition `(*)` as
`α^i β^j - α^j β^i + β^i - β^j + α^j - α^i = det [[α^i - 1, β^i - 1], [α^j - 1, β^j - 1]] ≠ 0`
for all nonzero integers `i ≠ j`, asks for a simple condition on `P` (or `α, β`) equivalent to
`(*)`, and asks whether `(*)` is decidable for integer polynomials. The parent statement
`mo-160467` formalized only the determinant identity and the recurrence-value motivation.

This corrected edition formalizes:
1. The parent identity and recurrence-multiplicity equivalence for all `α, β ∈ ℂˣ` and distinct
   nonzero `i, j ∈ ℤ`.
2. The `p`-adic valuation sufficient condition from comments 1 and 2 on the question (valid for
   every prime `p`, including `p = 2`): if `a, b, c ∈ ℤ` are nonzero and some prime `p` satisfies
   `v_p(a) ≠ v_p(b)`, `v_p(c) ≠ v_p(b)`, and `2 v_p(b) < v_p(a) + v_p(c)`, then the roots `α, β`
   of `a x^2 + b x + c = 0` satisfy `(*)`.
3. A complete equivalence for positive real roots `α, β > 0`: `(*)` holds if and only if
   `α ≠ 1`, `β ≠ 1`, and `α ≠ β`.
4. Explicit necessary conditions for any `α, β ∈ ℂˣ`: `(*)` implies that for every nonzero
   `k ∈ ℤ`, `α^k ≠ 1`, `β^k ≠ 1`, and `α^k ≠ β^k` (in particular `α ≠ ±β` and `α, β ≠ ±1`), and
   also `α + β ≠ -1` and `α + β + α β ≠ 0`.

Not covered: a general necessary-and-sufficient condition and decidability algorithm for
arbitrary integer quadratic polynomials (for example, complex-conjugate roots or mixed-sign real
roots where no prime satisfies the valuation inequality).
-/

namespace OMA.S_mo_160467_c2

/-- The shifted `2 × 2` Vandermonde quantity in `(*)`. -/
noncomputable def detVal (α β : ℂ) (i j : ℤ) : ℂ :=
  α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i

/-- Condition `(*)` from MathOverflow 160467 for a pair of roots `(α, β)`. -/
def SatisfiesStar (α β : ℂ) : Prop :=
  ∀ i j : ℤ, i ≠ 0 → j ≠ 0 → i ≠ j → detVal α β i j ≠ 0

theorem main :
    (∀ (α β : ℂ) (i j : ℤ), α ≠ 0 → β ≠ 0 → i ≠ 0 → j ≠ 0 → i ≠ j →
      (detVal α β i j = (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1)) ∧
      (detVal α β i j = 0 ↔
        ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
          c₁ * α ^ i + c₂ * β ^ i = c₁ + c₂ ∧ c₁ * α ^ j + c₂ * β ^ j = c₁ + c₂)) ∧
    (∀ (a b c : ℤ) (α β : ℂ), a ≠ 0 → b ≠ 0 → c ≠ 0 →
      α + β = -(b : ℂ) / a → α * β = (c : ℂ) / a →
      (∃ p : ℕ, p.Prime ∧ padicValInt p a ≠ padicValInt p b ∧
        padicValInt p c ≠ padicValInt p b ∧
        2 * padicValInt p b < padicValInt p a + padicValInt p c) →
      SatisfiesStar α β) ∧
    (∀ (α β : ℝ), 0 < α → 0 < β →
      (SatisfiesStar (α : ℂ) (β : ℂ) ↔ α ≠ 1 ∧ β ≠ 1 ∧ α ≠ β)) ∧
    (∀ (α β : ℂ), α ≠ 0 → β ≠ 0 → SatisfiesStar α β →
      (∀ k : ℤ, k ≠ 0 → α ^ k ≠ 1 ∧ β ^ k ≠ 1 ∧ α ^ k ≠ β ^ k) ∧
      α + β ≠ -1 ∧ α + β + α * β ≠ 0) := by sorry

end OMA.S_mo_160467_c2
