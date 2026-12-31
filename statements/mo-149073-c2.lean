-- corrects: mo-149073
import Mathlib

/-!
# Elements of `sl_2(ℝ)` that exponentiate to the center of `SL_2(ℝ)`

Source: https://mathoverflow.net/questions/149073
Parent formalization: `statements/mo-149073.lean` (submitted by @Genbox, AI-generated with
Claude Code, model claude-sonnet-5-5).
Credit: @yhay81

The question (posted by Samuel Monnier) asks for generalizations of the Stiefel-diagram
characterization of the preimage of the center `Z(G)` under the exponential map to non-compact
or infinite-dimensional Lie groups. An update by Samuel Monnier states that for `SL(2, ℝ)`, the
preimage of the center consists of the matrices `[[a, b], [-(k^2 π^2 + a^2)/b, -a]]` with
`a ∈ ℝ`, `b ∈ ℝ*`, `k ∈ ℕ`. In comments, Venkataramana notes the compact-subgroup reduction for
linear connected semisimple Lie groups, Jim Humphreys comments on non-surjectivity of `exp` and
small-rank matrix groups, and Yannick Voglaire cites Hochschild's theorem and Wüstner's
classification (replying to Benjamin). An answer by Dietrich Burde (not accepted) remarks that
`exp(Z(𝔤)) ⊆ Z(G)` and proves that a nilpotent element `X` of a linear centerfree Lie algebra
with `exp(X) ∈ Z(G)` must be `0`; in a comment on that answer, Samuel Monnier notes that the
preimage of the center is invariant under the adjoint action.

The former edition (`mo-149073`, flagged 2026-11-30) states only one direction of the `SL(2, ℝ)`
update for `b ≠ 0` and `k ≥ 1`. This edition states:
1. The full characterization of the preimage of the center of `SL(2, ℝ)` inside `sl_2(ℝ)` (both
   directions, including the `M = 0` case missing when `b ≠ 0` is required): a traceless real
   `2 × 2` matrix `M` has `exp M` in the center of `SL(2, ℝ)` if and only if `M = 0` or
   `M = !![a, b; -(k^2 π^2 + a^2) / b, -a]` for some `a : ℝ`, `b ≠ 0`, and `k ≥ 1`.
2. The `k = 0` correction (`b ≠ 0` gives a nonzero nilpotent matrix whose exponential is not
   central) and the `(-1)^k • 1` formula from the former edition verbatim.
3. Both the `SL(2, ℝ)` instance of Dietrich Burde's nilpotent lemma (`M` traceless, nilpotent,
   `exp M` central in `SL(2, ℝ)` implies `M = 0`) and adjoint-orbit invariance under `GL_2(ℝ)`.

Not covered: generalizations of the Stiefel-diagram characterization to arbitrary non-compact
or infinite-dimensional Lie groups, Dietrich Burde's nilpotent lemma for general linear
centerfree Lie algebras, Hochschild's theorem, and Wüstner's classification.
-/

namespace OMA.S_mo_149073_c2

/-- A real `2 × 2` matrix lies in the center of `SL(2, ℝ)`. -/
def InCenterSL2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A.det = 1 ∧ ∀ g : Matrix (Fin 2) (Fin 2) ℝ, g.det = 1 → A * g = g * A

theorem main :
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.trace = 0 →
      (InCenterSL2 (NormedSpace.exp M) ↔
        M = 0 ∨ ∃ (a b : ℝ) (k : ℕ), b ≠ 0 ∧ 1 ≤ k ∧
          M = !![a, b; -((k : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) / b, -a])) ∧
    (∀ (a b : ℝ) (k : ℕ), b ≠ 0 → 1 ≤ k →
      NormedSpace.exp (!![a, b; -((k : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) / b, -a] :
          Matrix (Fin 2) (Fin 2) ℝ) =
        ((-1 : ℝ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ (a b : ℝ), b ≠ 0 →
      ¬ InCenterSL2 (NormedSpace.exp (!![a, b; -a ^ 2 / b, -a] :
          Matrix (Fin 2) (Fin 2) ℝ))) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.trace = 0 → IsNilpotent M →
      InCenterSL2 (NormedSpace.exp M) → M = 0) ∧
    (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
      InCenterSL2 (NormedSpace.exp M) →
        InCenterSL2 (NormedSpace.exp ((U : Matrix (Fin 2) (Fin 2) ℝ) * M *
          ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ)))) := by
  sorry

end OMA.S_mo_149073_c2
