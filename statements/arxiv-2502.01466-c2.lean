-- corrects: arxiv-2502.01466
import Mathlib

/-!
# Domain monotonicity of the principal clamped transmission eigenvalue

Source: https://arxiv.org/abs/2502.01466
Credit: @marcusbuffett

Sections 1 and 6 of arXiv:2502.01466 ask whether the first positive real
clamped transmission eigenvalue `k₁(D)` of a planar scatterer `D` is monotone
decreasing with respect to `D`, analogously to the first Dirichlet eigenvalue.
The parent formalization compared arbitrary analytic regions by strict area
inequality `volume D₁ < volume D₂`, which is refuted by long thin versus round
ellipses. The same authors later formalized and proved domain inclusion
monotonicity in arXiv:2611.04741 (Theorem 3.2, Qi, Harris, and Kleefeld):
if `D₁ ⊆ D₂`, then `k₁(D₂) ≤ k₁(D₁)`.

This corrected edition keeps the parent definitions `Plane`, `AnalyticRegion`,
`energyDensity`, `quadraticForm`, and `IsSubcritical` verbatim, replaces
`volume D₁ < volume D₂` with domain inclusion `D₁ ⊆ D₂`, and defines
`firstEigenvalueBound D` as the supremum of all positive subcritical wave
numbers. It states:
1. direct monotonicity of subcriticality (`D₁ ⊆ D₂` and `IsSubcritical D₂ k`
   imply `IsSubcritical D₁ k`),
2. for every analytic region `D`, `firstEigenvalueBound D` is strictly
   positive, the set of positive subcritical wave numbers is bounded above,
   and `firstEigenvalueBound D` is itself subcritical, and
3. domain monotonicity `D₁ ⊆ D₂ → firstEigenvalueBound D₂ ≤ firstEigenvalueBound D₁`.

Not covered: the strict inequality `firstEigenvalueBound D₂ < firstEigenvalueBound D₁`
when `volume (D₂ \ D₁) > 0` (which relies on unique continuation), and the PDE
variational theorem identifying `firstEigenvalueBound D` with an eigenvalue of
Eq. (16) in arXiv:2502.01466.
-/

open MeasureTheory Set Function
open scoped ENNReal

namespace OMA.S_arxiv_2502_01466_c2

abbrev Plane := ℝ × ℝ

def AnalyticRegion (D : Set Plane) : Prop :=
  IsOpen D ∧ Bornology.IsBounded D ∧ IsConnected D ∧
    ∀ p ∈ frontier D, ∃ U : Set Plane, IsOpen U ∧ p ∈ U ∧
      ∃ g : Plane → ℝ, AnalyticOnNhd ℝ g U ∧ fderiv ℝ g p ≠ 0 ∧
        D ∩ U = {p | g p < 0} ∩ U

noncomputable def energyDensity (f : Plane → ℝ) (p : Plane) : ℝ :=
  (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2

noncomputable def quadraticForm (D : Set Plane) (k : ℝ) (f : Plane → ℝ) : ℝ :=
  (∫ p, energyDensity f p) + k ^ 2 * ((∫ p, f p ^ 2) - 2 * (∫ p in D, f p ^ 2))

def IsSubcritical (D : Set Plane) (k : ℝ) : Prop :=
  ∀ f : Plane → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → 0 ≤ quadraticForm D k f

noncomputable def firstEigenvalueBound (D : Set Plane) : ℝ :=
  sSup {k : ℝ | 0 < k ∧ IsSubcritical D k}

theorem main :
    (∀ (D₁ D₂ : Set Plane), AnalyticRegion D₁ → AnalyticRegion D₂ →
      D₁ ⊆ D₂ → ∀ k > 0, IsSubcritical D₂ k → IsSubcritical D₁ k) ∧
    (∀ (D : Set Plane), AnalyticRegion D →
      0 < firstEigenvalueBound D ∧
      BddAbove {k : ℝ | 0 < k ∧ IsSubcritical D k} ∧
      IsSubcritical D (firstEigenvalueBound D)) ∧
    (∀ (D₁ D₂ : Set Plane), AnalyticRegion D₁ → AnalyticRegion D₂ →
      D₁ ⊆ D₂ → firstEigenvalueBound D₂ ≤ firstEigenvalueBound D₁) := by
  sorry

end OMA.S_arxiv_2502_01466_c2
