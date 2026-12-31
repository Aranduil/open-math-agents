-- corrects: mo-402575
import Mathlib

/-!
# Bounds on the sum of entries of the inverse RBF covariance matrix

Source: https://mathoverflow.net/questions/402575 (question, comments, and score-0 answer)
Formalization: original parent statement (`n = 2` case) AI-generated with Codex, submitted by @Genbox.
Credit: @yhay81

Given points `x₁, ..., xₙ ∈ ℝᵈ` and bandwidth `σ > 0`, the RBF covariance matrix is
`K_{ij} = exp(-‖xᵢ - xⱼ‖² / (2 σ²))`. The question asks for an upper bound `M` such that
`1ᵀ K⁻¹ 1 ≤ M`; in comments, the asker confirms wanting a single real constant `M` valid for all
`n` and all point configurations `x₁, ..., xₙ`, and the answer derives the spectral upper bound
`1ᵀ K⁻¹ 1 ≤ n / λ_min(K)` together with a Gershgorin remark for separated points.

The parent statement formalized only the `2 × 2` case.
This corrected edition states:
1. The parent `n = 2` statement verbatim.
2. Universal two-sided bounds for every positive-definite real symmetric matrix
   `K : Matrix (Fin n) (Fin n) ℝ` (`n ≥ 1`):
   `n² / (1ᵀ K 1) ≤ 1ᵀ K⁻¹ 1`, and if `λ_min > 0` satisfies `λ_min ‖v‖² ≤ vᵀ K v` for all `v`,
   then `1ᵀ K⁻¹ 1 ≤ n / λ_min`.
3. The explicit Gershgorin upper bound for separated points: for any `d ≥ 1`, `σ > 0`, `n ≥ 1`,
   `x : Fin n → Fin d → ℝ`, and `δ < 1` with `∑_{j ≠ i} K_{ij} ≤ δ` for every `i`, `K` is positive
   definite (hence invertible) and `1ᵀ K⁻¹ 1 ≤ n / (1 - δ)`.
4. Negative answer to the uniform-constant question: for every `d ≥ 1`, `σ > 0`, and `M : ℝ`,
   there exist `n ≥ 1` and pairwise distinct points `x : Fin n → Fin d → ℝ` such that
   `rbfMatrix d n σ x` is positive definite (hence invertible) and `M < 1ᵀ K⁻¹ 1`.

Not covered: the exact finite-`n` supremum of `1ᵀ K⁻¹ 1` over distinct configurations in `ℝᵈ`
for fixed `n ≥ 3` (and positive-definiteness of `rbfMatrix` for arbitrarily close distinct points
without a separation hypothesis).
-/

open Matrix

namespace OMA.S_mo_402575_c2

/-- The `n × n` RBF covariance matrix `K_{ij} = exp(-‖xᵢ - xⱼ‖² / (2 σ²))` for points in `ℝᵈ`. -/
noncomputable def rbfMatrix (d n : ℕ) (σ : ℝ) (x : Fin n → Fin d → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (-(∑ k : Fin d, (x i k - x j k) ^ 2) / (2 * σ ^ 2))

/-- The sum of all entries `1ᵀ A 1 = ∑ i, ∑ j, A i j`. -/
def entrySum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j

theorem main :
    (∀ r : ℝ, 0 ≤ r → r < 1 →
      let K : Matrix (Fin 2) (Fin 2) ℝ := !![1, r; r, 1]
      let J : Matrix (Fin 2) (Fin 2) ℝ :=
        !![1 / (1 - r ^ 2), -r / (1 - r ^ 2); -r / (1 - r ^ 2), 1 / (1 - r ^ 2)]
      K * J = 1 ∧ (∑ i, ∑ j, J i j) = 2 / (1 + r) ∧ (∑ i, ∑ j, J i j) ≤ 2) ∧
    (∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → K.PosDef →
      (n : ℝ) ^ 2 / entrySum K ≤ entrySum K⁻¹ ∧
      ∀ lam : ℝ, 0 < lam →
        (∀ v : Fin n → ℝ, lam * ∑ i, (v i) ^ 2 ≤ dotProduct v (K.mulVec v)) →
        entrySum K⁻¹ ≤ (n : ℝ) / lam) ∧
    (∀ (d n : ℕ) (σ δ : ℝ) (x : Fin n → Fin d → ℝ),
      1 ≤ d → 0 < σ → 1 ≤ n → δ < 1 →
      (∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, rbfMatrix d n σ x i j ≤ δ) →
      (rbfMatrix d n σ x).PosDef ∧ entrySum (rbfMatrix d n σ x)⁻¹ ≤ (n : ℝ) / (1 - δ)) ∧
    (∀ (d : ℕ) (σ M : ℝ), 1 ≤ d → 0 < σ →
      ∃ (n : ℕ) (x : Fin n → Fin d → ℝ),
        1 ≤ n ∧ Function.Injective x ∧ (rbfMatrix d n σ x).PosDef ∧
        M < entrySum (rbfMatrix d n σ x)⁻¹) := by
  sorry

end OMA.S_mo_402575_c2
