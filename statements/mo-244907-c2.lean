-- corrects: mo-244907
import Mathlib

/-!
# Necessary and sufficient Schur-complement characterization for spanning of `(v_i, α_i v_i)`

Source: https://mathoverflow.net/questions/244907
Credit: @SultanovIlnur

Given a family of vectors `v_i ∈ ℝ^n` spanning `ℝ^n` and scalars `α_i ∈ ℝ`, the question asks for
conditions under which the lifted family `(v_i, α_i v_i) ∈ ℝ^{2n}` spans `ℝ^{2n}`.

The former edition (`mo-244907`) formalized only two special partial observations (all `α_i` equal;
or two distinct level sets each spanning `ℝ^n`) and explicitly omitted the general necessary and
sufficient characterization.

Here we formalize the complete general Schur-complement characterization:
1. For any spanning family `v : ι → (Fin n → ℝ)`, any scalars `α : ι → ℝ`, and any linear map
   `T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)` agreeing with `v (b j) ↦ α (b j) • v (b j)` on a basis
   extracted from `v` (specifically `LinearIndependent ℝ (v ∘ b)` so `v ∘ b` is a basis of `ℝ^n`),
   the lifted family `(v i, α i • v i)` spans `ℝ^n × ℝ^n` if and only if the Schur-complement
   residuals `α i • v i - T (v i)` span `ℝ^n`.
2. In the square `2n`-vector matrix case `V₁, V₂ ∈ M_n(ℝ)` with `V₁` invertible and diagonal
   matrices `A₁ = diag(α₁)`, `A₂ = diag(α₂)`, the block matrix `[[V₁, V₂], [V₁ A₁, V₂ A₂]]` is
   invertible (its columns span `ℝ^{2n}`) if and only if the Schur complement
   `V₂ A₂ - V₁ A₁ V₁⁻¹ V₂` is invertible.
-/

namespace OMA.S_mo_244907_c2

theorem main :
    (∀ (n : ℕ) (ι : Type) (v : ι → (Fin n → ℝ)) (α : ι → ℝ)
      (b : Fin n → ι) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
      LinearIndependent ℝ (v ∘ b) →
      (∀ j : Fin n, T (v (b j)) = α (b j) • v (b j)) →
      (Submodule.span ℝ (Set.range fun i => (v i, α i • v i)) = ⊤ ↔
        Submodule.span ℝ (Set.range fun i => α i • v i - T (v i)) = ⊤)) ∧
    (∀ (n : ℕ) (V₁ V₂ : Matrix (Fin n) (Fin n) ℝ) (α₁ α₂ : Fin n → ℝ),
      IsUnit V₁.det →
      (IsUnit (Matrix.fromBlocks V₁ V₂ (V₁ * Matrix.diagonal α₁) (V₂ * Matrix.diagonal α₂)).det ↔
        IsUnit (V₂ * Matrix.diagonal α₂ - V₁ * Matrix.diagonal α₁ * V₁⁻¹ * V₂).det)) := by
  sorry

end OMA.S_mo_244907_c2
