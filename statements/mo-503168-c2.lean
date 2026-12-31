-- corrects: mo-503168
import Mathlib

/-!
# Optimal constants in the Cauchy projection surface-area inequality for non-convex sets in `R^(n+1)`

Source: https://mathoverflow.net/questions/503168 (Lekh Bhatia, 2025-10-28).

The parent statement `mo-503168` (`statements/mo-503168.lean` blob `f4661d2d6c7e` and proof
`proofs/mo-503168.lean` blob `7676f8c2244b`, added and merged in batch PR #170315 `@CydeWeys`,
2026-12-01, holding 47 pts on the live API; earlier unmerged PRs #122162 and #122293 `@CydeWeys`,
2026-11-29, and open PR #142240 `@julianibarz`, 2026-11-30; flagged in
`content/community_review.json` and review issue #188517) restricted the problem to `n = 2` and a
single special planar class (finite unions of axis-parallel rectangles), omitting higher dimensions,
general curved / rectifiable non-convex boundaries, the universal `C = 2` bound, and the failure
of `C = 1` under the bare closure-of-interior condition.

This corrected edition works in EVERY Euclidean dimension `d = n + 1 >= 2` (`n >= 1`) with the
standard spherical surface measure `sigma = volume.toSphere` on `S^n`, orthogonal hyperplane
projections `pi_u : R^(n+1) -> u^perp ~= R^n`, unit-ball volume `omega_n`, and general countable
piecewise-`C^1` hypersurface boundary covers `IsBoundaryCover` (covering smooth domains, curved
non-convex bodies, polyhedra, flat `n`-dimensional pieces, and countable rectifiable unions):
1. **Universal Non-Convex Bound (`C = 2`, All Dimensions `n + 1 >= 2`)**:
   For every compact set `E subseteq R^(n+1)` whose topological boundary `frontier E` admits a
   finite-area countable piecewise-`C^1` boundary cover `P`,
   `(1 / omega_n) * int_{S^n} |pi_u(E)| d sigma(u) <= 2 * coverArea P`.
2. **Sharp Bound (`C = 1`) for Bounded Open Sets and Projection-Regular Compact Sets (All `n >= 1`)**:
   - For every bounded open set `U subseteq R^(n+1)` with a finite-area piecewise-`C^1` boundary
     cover `P` of `frontier U`,
     `(1 / omega_n) * int_{S^n} |pi_u(U)| d sigma(u) <= coverArea P`.
   - Consequently, for every compact set `E subseteq R^(n+1)` satisfying the projection-regularity
     condition `forall u, |pi_u(E)| = |pi_u(interior E)|` (which includes convex bodies, smooth
     domains, polyhedra, and non-convex shells) with finite-area boundary cover `P` of `frontier E`,
     `(1 / omega_n) * int_{S^n} |pi_u(E)| d sigma(u) <= coverArea P`.
3. **Sharpness of `C = 1` and Explicit Non-Convex Smooth Body (All `n >= 1`)**:
   - The closed unit ball `closedBall 0 1` in `R^(n+1)` achieves exact equality
     `cauchyInt (closedBall 0 1) = unitSphereArea n = coverArea P` (so no constant `C < 1` works).
   - For every `0 < r < 1`, the non-convex spherical shell `{x : R^(n+1) | r <= ||x|| <= 1}` is
     non-convex, projection-regular, has `cauchyInt = unitSphereArea n`, and admits an exact
     boundary cover of area `(1 + r^n) * unitSphereArea n` (strict `C = 1` inequality).
4. **Sharpness of `C = 2` on Flat `n`-Disks (All `n >= 1`)**:
   The flat closed unit `n`-disk `flatDisk n = {x : R^(n+1) | x (Fin.last n) = 0 /\ ||x|| <= 1}`
   has `cauchyInt (flatDisk n) = 2 * unitBallVol n` and admits an exact boundary cover of area
   `unitBallVol n` (ratio exactly `2`, so no constant `C < 2` works for general compact sets).
5. **Failure of `C = 1` Under Bare `E = closure (interior E)` + Rectifiable Boundary (All `n >= 1`)**:
   For every `n >= 1` and every `eps > 0`, there exists a compact set `E subseteq R^(n+1)` with
   `E = closure (interior E)` and a finite-area countable piecewise-`C^1` boundary cover `P` of
   `frontier E` such that `0 < coverArea P` and `(2 - eps) * coverArea P < cauchyInt E` (showing
   the supremum ratio remains `2`, refuting the closure-of-interior sufficiency claim in all
   dimensions `n + 1 >= 2`).

Earlier work:
- MathOverflow 503168 (Inequality for Cauchy surface area formula, asked by Lekh Bhatia on
  2025-10-28; 1 self-answer by Lekh Bhatia on 2025-11-01; 5 comments on 2025-10-28 by Fedor Petrov,
  Lekh Bhatia, and Iosif Pinelis):
  * Fedor Petrov (2025-10-28) noted that `C_n = 2` holds in general since a projection of a convex
    body covers almost every point twice.
  * Iosif Pinelis (2025-10-28) observed that `C_n = 2` is optimal already for planar pieces and
    suggested `C_n = 1` when `E = closure (interior E)`.
  * Lekh Bhatia (answer, 2025-11-01) gave the Crofton line-intersection counting argument for
    `C_n = 1` on sets with rectifiable boundary, assuming `|pi_u(E)| <= (1/2) int N_u(x) dx`.
- Classical integral geometry / geometric measure theory background (published results formalized
  here): Cauchy's surface area formula (A.-L. Cauchy, 1841/1850), the Cauchy-Crofton / integral-
  geometric area formula (H. Federer, Geometric Measure Theory, 1969, Theorem 3.2.26; R. Schneider,
  Convex Bodies: The Brunn-Minkowski Theory; F. Morgan, Geometric Measure Theory) yield Parts 1-4.
- Review issue #188517 (opened by `@WorldianAI`, 2026-12-03; confirmed by `@jswiergo`, 2026-12-04,
  `@Cameron-Lyons`, 2026-12-19, and `@CydeWeys`, 2026-12-19, with non-counted `/confirm` by
  `@sassmama27`, 2026-12-08; closed 2026-12-24 and recorded in `content/community_review.json`;
  prose review discussion only, no Lean proof was posted): in his 2026-12-19 confirmation comment,
  `@Cameron-Lyons` observed the accumulating-disks counterexample (`[0, 1] x {0}` plus disjoint
  closed disks accumulating on it) showing that rectifiable boundary plus `E = closure (interior E)`
  does NOT force `C_n = 1`, which Part 5 formalizes and generalizes to all dimensions `n + 1 >= 2`.
- Upstream parent `mo-503168`: merged batch PR #170315 (`@CydeWeys`, created and merged 2026-12-01,
  head `b62fcc3087`, merge `62653294dd`, adding `statements/mo-503168.lean` blob `f4661d2d6c7e` and
  `proofs/mo-503168.lean` blob `7676f8c2244b`, holding 47 pts on the live API); earlier closed
  unmerged PRs #122162 and #122293 (`@CydeWeys`, 2026-11-29); open PR #142240 (`@julianibarz`,
  2026-11-30).
- This edition claims only this Lean 4 formulation and proof.
-/

namespace OMA.S_mo_503168_c2

open MeasureTheory Metric

/-- `d`-dimensional Euclidean space. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `n`-dimensional Lebesgue volume `omega_n` of the unit ball in `Euc n`. -/
noncomputable def unitBallVol (n : ℕ) : ℝ :=
  (volume (ball (0 : Euc n) 1)).toReal

/-- `n`-dimensional spherical surface area `kappa_n` of the unit sphere `S^n` in `Euc (n + 1)`. -/
noncomputable def unitSphereArea (n : ℕ) : ℝ :=
  (volume.toSphere (Set.univ : Set (sphere (0 : Euc (n + 1)) 1))).toReal

/-- Orthogonal projection `pi_u : Euc (n + 1) -> Euc n` onto `u^perp` identified isometrically with
`Euc n` (its image volume is independent of the chosen orthonormal basis of `u^perp`). -/
noncomputable def projMap {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1) :
    Euc (n + 1) →L[ℝ] Euc n :=
  have hex : Nonempty ((Submodule.span ℝ {(u : Euc (n + 1))})ᗮ ≃ₗᵢ[ℝ] Euc n) := by
    have hu : (u : Euc (n + 1)) ≠ 0 := by
      intro h
      have h1 : ‖(u : Euc (n + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      rw [h, norm_zero] at h1
      norm_num at h1
    have hfin : Module.finrank ℝ (Submodule.span ℝ {(u : Euc (n + 1))})ᗮ = n := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {(u : Euc (n + 1))})
      have hspan : Module.finrank ℝ (Submodule.span ℝ {(u : Euc (n + 1))}) = 1 :=
        finrank_span_singleton hu
      have htot : Module.finrank ℝ (Euc (n + 1)) = n + 1 := by simp [Euc]
      omega
    exact ⟨(stdOrthonormalBasis ℝ (Submodule.span ℝ {(u : Euc (n + 1))})ᗮ).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfin))⟩
  (Classical.choice hex).toContinuousLinearMap.comp
    (Submodule.orthogonalProjectionOnto (Submodule.span ℝ {(u : Euc (n + 1))})ᗮ)

/-- `n`-dimensional Lebesgue measure of the orthogonal projection `pi_u(E)`. -/
noncomputable def projMeasure {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1)
    (E : Set (Euc (n + 1))) : ENNReal :=
  volume (projMap u '' E)

/-- Normalized Cauchy projection average `(1 / omega_n) * int_{S^n} |pi_u(E)| d sigma(u)`. -/
noncomputable def cauchyInt {n : ℕ} (E : Set (Euc (n + 1))) : ℝ :=
  (∫⁻ u : sphere (0 : Euc (n + 1)) 1, projMeasure u E ∂volume.toSphere).toReal /
    unitBallVol n

/-- `n x n` Gram matrix of a linear map `L : Euc n ->L[R] Euc (n + 1)`. -/
noncomputable def gramMatrix {n : ℕ} (L : Euc n →L[ℝ] Euc (n + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    inner ℝ (L (EuclideanSpace.single i 1)) (L (EuclideanSpace.single j 1))

/-- `n`-dimensional area Jacobian `sqrt |det (L^T L)|` of a linear map `L : Euc n ->L[R] Euc (n + 1)`. -/
noncomputable def areaJac {n : ℕ} (L : Euc n →L[ℝ] Euc (n + 1)) : ℝ :=
  Real.sqrt |(gramMatrix L).det|

/-- An embedded `C^1` hypersurface patch in `Euc (n + 1)` parametrized over an open domain in
`Euc n`. -/
structure C1Patch (n : ℕ) where
  dom : Set (Euc n)
  dom_open : IsOpen dom
  map : Euc n → Euc (n + 1)
  contDiffOn : ContDiffOn ℝ 1 map dom
  injOn : Set.InjOn map dom

/-- `n`-dimensional surface area of a single `C^1` hypersurface patch. -/
noncomputable def patchArea {n : ℕ} (P : C1Patch n) : ENNReal :=
  ∫⁻ x in P.dom, ENNReal.ofReal (areaJac (fderiv ℝ P.map x))

/-- A countable pairwise-disjoint piecewise-`C^1` hypersurface cover of a boundary set `B`, up to
a lower-dimensional seam `Z` whose projection onto every hyperplane `u^perp` has measure zero. -/
def IsBoundaryCover {n : ℕ} (B : Set (Euc (n + 1))) (P : ℕ → C1Patch n) : Prop :=
  Pairwise (fun i j => Disjoint ((P i).map '' (P i).dom) ((P j).map '' (P j).dom)) ∧
  ∃ Z : Set (Euc (n + 1)),
    (∀ u : sphere (0 : Euc (n + 1)) 1, volume (projMap u '' Z) = 0) ∧
    B ⊆ (⋃ k, (P k).map '' (P k).dom) ∪ Z

/-- Total `n`-dimensional surface area of a countable piecewise-`C^1` boundary cover. -/
noncomputable def coverArea {n : ℕ} (P : ℕ → C1Patch n) : ℝ :=
  (∑' k, patchArea (P k)).toReal

/-- Closed spherical shell `{x : Euc (n + 1) | r <= ||x|| <= 1}`. -/
def sphericalShell (n : ℕ) (r : ℝ) : Set (Euc (n + 1)) :=
  { x : Euc (n + 1) | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1 }

/-- Flat closed unit `n`-disk `{x : Euc (n + 1) | x (Fin.last n) = 0 /\ ||x|| <= 1}` in `R^(n+1)`. -/
def flatDisk (n : ℕ) : Set (Euc (n + 1)) :=
  { x : Euc (n + 1) | x (Fin.last n) = 0 ∧ ‖x‖ ≤ 1 }

/-- Optimal constants `C = 2` (general compact) and `C = 1` (bounded open / projection-regular
compact), sharpness witnesses, non-convex shell, and closure-of-interior counterexample in all
dimensions `n + 1 >= 2` (MathOverflow 503168). -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (∀ (E : Set (Euc (n + 1))) (P : ℕ → C1Patch n),
        IsCompact E → IsBoundaryCover (frontier E) P → (∑' k, patchArea (P k)) ≠ ⊤ →
          cauchyInt E ≤ 2 * coverArea P) ∧
      (∀ (U : Set (Euc (n + 1))) (P : ℕ → C1Patch n),
        IsOpen U → Bornology.IsBounded U → IsBoundaryCover (frontier U) P →
        (∑' k, patchArea (P k)) ≠ ⊤ →
          cauchyInt U ≤ coverArea P) ∧
      (∀ (E : Set (Euc (n + 1))) (P : ℕ → C1Patch n),
        IsCompact E →
        (∀ u : sphere (0 : Euc (n + 1)) 1, projMeasure u E = projMeasure u (interior E)) →
        IsBoundaryCover (frontier E) P → (∑' k, patchArea (P k)) ≠ ⊤ →
          cauchyInt E ≤ coverArea P) ∧
      (cauchyInt (closedBall (0 : Euc (n + 1)) 1) = unitSphereArea n ∧
        ∃ P : ℕ → C1Patch n,
          IsBoundaryCover (frontier (closedBall (0 : Euc (n + 1)) 1)) P ∧
          (∑' k, patchArea (P k)) ≠ ⊤ ∧
          coverArea P = unitSphereArea n) ∧
      (∀ r : ℝ, 0 < r → r < 1 →
        ¬ Convex ℝ (sphericalShell n r) ∧
        (∀ u : sphere (0 : Euc (n + 1)) 1,
          projMeasure u (sphericalShell n r) = projMeasure u (interior (sphericalShell n r))) ∧
        cauchyInt (sphericalShell n r) = unitSphereArea n ∧
        ∃ P : ℕ → C1Patch n,
          IsBoundaryCover (frontier (sphericalShell n r)) P ∧
          (∑' k, patchArea (P k)) ≠ ⊤ ∧
          coverArea P = (1 + r ^ n) * unitSphereArea n) ∧
      (cauchyInt (flatDisk n) = 2 * unitBallVol n ∧
        ∃ P : ℕ → C1Patch n,
          IsBoundaryCover (frontier (flatDisk n)) P ∧
          (∑' k, patchArea (P k)) ≠ ⊤ ∧
          coverArea P = unitBallVol n) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ (E : Set (Euc (n + 1))) (P : ℕ → C1Patch n),
          IsCompact E ∧ E = closure (interior E) ∧
          IsBoundaryCover (frontier E) P ∧ (∑' k, patchArea (P k)) ≠ ⊤ ∧
          0 < coverArea P ∧ (2 - ε) * coverArea P < cauchyInt E) := by
  sorry

end OMA.S_mo_503168_c2
