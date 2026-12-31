-- corrects: mo-365299
import Mathlib

/-!
# Grassmannian projection Frobenius distance via Plucker coordinates for all G(q, D)

Source: https://mathoverflow.net/questions/365299
Original formalization (`mo-365299`): AI-generated with Codex, submitted by @Genbox.
Credit: @yhay81

What changed relative to `mo-365299`:
* `mo-365299` only verified the polynomial identity for `G(1, 2)` and explicitly excluded
  higher-dimensional Grassmannians.
* This corrected edition defines the Plucker coordinates `p_I(X) = det(X_I)` for arbitrary
  `1 ≤ q ≤ D` and orthonormal `D × q` real matrices `X` (`Xᵀ X = I_q`), defines the
  degree-0 homogeneous Plucker reconstruction of the orthogonal projection matrix `P = X Xᵀ`,
  and proves for all `1 ≤ q ≤ D`:
  1. `∑_I p_I(X)^2 = 1` (so the Plucker vector is nonzero and unit-norm, avoiding `0/0`).
  2. Scaling invariance: `pluckerProj hq (c • p) = pluckerProj hq p` for all `c ≠ 0`
     (so the reconstruction depends only on the projective Plucker coordinates).
  3. Exact projection recovery: `pluckerProj hq (plucker X) = X * Xᵀ` (hence invariant
     under orthogonal basis change `X ↦ X * Q`).
  4. Exact distance formula: the projection Frobenius distance
     `d(X₁, X₂) = √(‖X₁ X₁ᵀ - X₂ X₂ᵀ‖_F² / 2)` equals both
     `pluckerDist hq (plucker X₁) (plucker X₂)` and
     `√(q - ∑_{a,b} pluckerProj hq (plucker X₁) a b * pluckerProj hq (plucker X₂) a b)`.

Not covered:
* Complex-valued projective scaling `c ∈ ℂˣ` or holomorphic expressions in `ℂ[G(q, D)]`; the
  projection Frobenius distance on the real Grassmannian is real-algebraic (a degree-0 rational
  function of the real Plucker coordinates, reducing to a polynomial formula on unit-norm Plucker
  vectors).
-/

namespace OMA.S_mo_365299_c2

open scoped Matrix

/-- The Plucker coordinate of `X` at a `q`-element subset `I` of `Fin D`. -/
noncomputable def plucker {q D : ℕ} (X : Matrix (Fin D) (Fin q) ℝ)
    (I : {I : Finset (Fin D) // I.card = q}) : ℝ :=
  (X.submatrix (I.1.orderEmbOfFin I.2) id).det

/-- Signed Plucker coordinate obtained by prepending row `a` before a sorted `(q - 1)`-subset `S`. -/
noncomputable def signedPlucker {q D : ℕ} (hq : 1 ≤ q)
    (p : {I : Finset (Fin D) // I.card = q} → ℝ)
    (a : Fin D) (S : {S : Finset (Fin D) // S.card = q - 1}) : ℝ :=
  if h : a ∈ S.1 then 0
  else (-1 : ℝ) ^ (S.1.filter (· < a)).card *
    p ⟨insert a S.1, by rw [Finset.card_insert_of_notMem h, S.2]; omega⟩

/-- Homogeneous degree-0 reconstruction of the orthogonal projection `X Xᵀ` from Plucker
coordinates `p`. -/
noncomputable def pluckerProj {q D : ℕ} (hq : 1 ≤ q)
    (p : {I : Finset (Fin D) // I.card = q} → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun a b =>
    (∑ S : {S : Finset (Fin D) // S.card = q - 1},
      signedPlucker hq p a S * signedPlucker hq p b S) /
    (∑ I : {I : Finset (Fin D) // I.card = q}, (p I) ^ 2)

/-- Projection Frobenius distance `d(X₁, X₂) = ‖X₁ X₁ᵀ - X₂ X₂ᵀ‖_F / √2`. -/
noncomputable def projDist {q D : ℕ} (X₁ X₂ : Matrix (Fin D) (Fin q) ℝ) : ℝ :=
  Real.sqrt ((∑ a : Fin D, ∑ b : Fin D,
    ((X₁ * X₁ᵀ) a b - (X₂ * X₂ᵀ) a b) ^ 2) / 2)

/-- Projection Frobenius distance expressed purely in terms of Plucker coordinates. -/
noncomputable def pluckerDist {q D : ℕ} (hq : 1 ≤ q)
    (p₁ p₂ : {I : Finset (Fin D) // I.card = q} → ℝ) : ℝ :=
  Real.sqrt ((∑ a : Fin D, ∑ b : Fin D,
    (pluckerProj hq p₁ a b - pluckerProj hq p₂ a b) ^ 2) / 2)

theorem main :
    ∀ (q D : ℕ) (hq : 1 ≤ q) (_hqD : q ≤ D),
      (∀ X : Matrix (Fin D) (Fin q) ℝ, Xᵀ * X = 1 →
        ∑ I : {I : Finset (Fin D) // I.card = q}, (plucker X I) ^ 2 = 1) ∧
      (∀ (p : {I : Finset (Fin D) // I.card = q} → ℝ) (c : ℝ), c ≠ 0 →
        pluckerProj hq (c • p) = pluckerProj hq p) ∧
      (∀ X : Matrix (Fin D) (Fin q) ℝ, Xᵀ * X = 1 →
        pluckerProj hq (plucker X) = X * Xᵀ) ∧
      (∀ X₁ X₂ : Matrix (Fin D) (Fin q) ℝ, X₁ᵀ * X₁ = 1 → X₂ᵀ * X₂ = 1 →
        projDist X₁ X₂ = pluckerDist hq (plucker X₁) (plucker X₂) ∧
        projDist X₁ X₂ = Real.sqrt ((q : ℝ) -
          ∑ a : Fin D, ∑ b : Fin D,
            pluckerProj hq (plucker X₁) a b * pluckerProj hq (plucker X₂) a b)) := by
  sorry

end OMA.S_mo_365299_c2
