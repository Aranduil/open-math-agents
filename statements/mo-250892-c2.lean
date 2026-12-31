-- corrects: mo-250892
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Equality condition for a sum-of-eigenvalues bound on Hermitian matrices (corrected edition)

Source: https://mathoverflow.net/questions/250892
Credit: @Magicalliuning

Correction of `mo-250892` (originally submitted by @Genbox): the original statement did not
formalize Hermitian matrices, unitary diagonalizations, or eigenvalues at all, checking only
hardcoded matrix arithmetic on one 4x4 diagonal matrix with the eigenvalue interpretation left
to prose.

In the source, for two positive definite `N × N` Hermitian matrices `A` and `B` with eigenvalues
`λ₁(·) ≥ λ₂(·) ≥ ⋯ ≥ λ_N(·)` ordered nonincreasingly, the author observes the lower bound
`λ₁(A + B) + λ₂(A + B) ≥ λ₁(A) + λ₁(B) + λ_N(A) + λ_N(B)` (which holds for all `N ≥ 2` by Ky
Fan's maximum principle) and claims that equality occurs whenever `Tr(Q₁ Q₂*) = 0`, where
`A = Q₁ Λ₁ Q₁*` and `B = Q₂ Λ₂ Q₂*` are unitary diagonalizations.

This corrected edition formalizes that claimed equality condition genuinely for all `N ≥ 2`,
all positive definite `N × N` complex Hermitian matrices `A, B`, and all unitary
diagonalizations `A = Q₁ diag(d₁) Q₁*`, `B = Q₂ diag(d₂) Q₂*` with nonincreasing diagonal
entries `d₁, d₂` and `Tr(Q₁ Q₂*) = 0`. The claimed equality condition is false (prove
`OMA.disproof`), e.g. at `N = 4` with `A = B = diag(4, 3, 2, 1)`, `Q₁ = I`, and
`Q₂ = diag(1, 1, -1, -1)`.

Conventions:
* `ComplexOrder` provides the standard `StarOrderedRing` order on `ℂ` used by `Matrix.PosDef`.
* `eigDesc hM k` is the `k`-th largest eigenvalue of the Hermitian matrix `M` (`0`-indexed, so
  `k = 0` is `λ₁`, `k = 1` is `λ₂`, and `k = N - 1` is `λ_N`), obtained by sorting
  `hM.eigenvalues` in nonincreasing order via `Tuple.sort` and `Fin.rev`.
* Requiring `Antitone d₁` and `Antitone d₂` orders the diagonal entries of `Λ₁, Λ₂`
  nonincreasingly to match the source's eigenvalue ordering.
* Not covered: the open-ended naming question and general Horn/Lidskii inequalities.
-/

namespace OMA.S_mo_250892_c2

open scoped ComplexOrder

/-- The `k`-th largest eigenvalue (`0`-indexed) of a complex Hermitian matrix `A`. -/
noncomputable def eigDesc {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (k : Fin N) : ℝ :=
  hA.eigenvalues (Tuple.sort hA.eigenvalues (Fin.rev k))

/-- The equality condition claimed in MathOverflow 250892: if `A = Q₁ Λ₁ Q₁*` and
`B = Q₂ Λ₂ Q₂*` are positive definite `N × N` Hermitian matrices (`N ≥ 2`) with unitary
`Q₁, Q₂`, nonincreasing real diagonals `Λ₁, Λ₂`, and `Tr(Q₁ Q₂*) = 0`, then
`λ₁(A + B) + λ₂(A + B) = λ₁(A) + λ₁(B) + λ_N(A) + λ_N(B)`. -/
theorem main :
    ∀ (N : ℕ) (hN : 2 ≤ N) (A B : Matrix (Fin N) (Fin N) ℂ)
      (hA : A.PosDef) (hB : B.PosDef)
      (Q₁ Q₂ : Matrix.unitaryGroup (Fin N) ℂ) (d₁ d₂ : Fin N → ℝ),
      Antitone d₁ → Antitone d₂ →
      A = Q₁.1 * Matrix.diagonal (fun i => (d₁ i : ℂ)) * Q₁.1.conjTranspose →
      B = Q₂.1 * Matrix.diagonal (fun i => (d₂ i : ℂ)) * Q₂.1.conjTranspose →
      (Q₁.1 * Q₂.1.conjTranspose).trace = 0 →
      eigDesc (hA.add hB).isHermitian ⟨0, by omega⟩ +
        eigDesc (hA.add hB).isHermitian ⟨1, by omega⟩ =
      eigDesc hA.isHermitian ⟨0, by omega⟩ +
        eigDesc hB.isHermitian ⟨0, by omega⟩ +
        eigDesc hA.isHermitian ⟨N - 1, by omega⟩ +
        eigDesc hB.isHermitian ⟨N - 1, by omega⟩ := by
  sorry

end OMA.S_mo_250892_c2
