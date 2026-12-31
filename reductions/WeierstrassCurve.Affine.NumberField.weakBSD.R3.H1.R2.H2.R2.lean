import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2
import Mathlib

/-!
# Recovering the reflection law from real values of one completion

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
The arithmetic interface H1 is the restriction to real arguments of the
elliptic modularity equation of constantterm/gln (Apache-2.0),
Results/Clauses/EllipticCurves/Modularity/Statement.lean, lines 36–39,
revision 9924a353b78b2920c20fdf585ae0e302d6206451.

Only one analytic function on a half-plane is needed, for curves over
subfields of the algebraic closure of the rationals. Its values on the
right and the symmetry test near the center only use real inputs. H2
transports the Dirichlet series and the degree. H3 identifies *any*
gamma-completed branch by the identity theorem. H4 removes the shifted
conductor power, giving the same multiplier for all branches.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R2
open Filter Complex
open scoped Topology

def H1 : Prop :=
  ∀ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField k]
    (W : WeierstrassCurve k) [W.IsElliptic],
    ∃ (N : ℕ) (η : ℂ) (Λ : ℂ → ℂ), 0 < N ∧
      AnalyticOnNhd ℂ Λ {s | 1 / 2 < s.re} ∧
      (∀ x : ℝ, 3 / 2 < x → Λ x = (N : ℂ) ^ (((x : ℂ) - 1/2) / 2) *
        Gammaℂ x ^ Module.finrank ℚ k * W.LSeries x) ∧
      (∀ x : ℝ, 1 / 2 < x → x < 3 / 2 → Λ x = η * Λ (2 - x))

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField k)
      (W : WeierstrassCurve k) (_ : W.IsElliptic),
      Module.finrank ℚ K = Module.finrank ℚ k ∧ E.LSeries = W.LSeries

def H3 : Prop :=
  ∀ (N d : ℕ) (Λ F : ℂ → ℂ), 0 < N →
    AnalyticOnNhd ℂ Λ {s | 1 / 2 < s.re} → AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ x : ℝ, 3 / 2 < x → Λ x = (N : ℂ) ^ (((x : ℂ) - 1/2) / 2) *
      Gammaℂ x ^ d * (F x * ((Gammaℂ x)⁻¹) ^ d)) →
    ∀ s : ℂ, 1 / 2 < s.re → Λ s = (N : ℂ) ^ ((s - 1/2) / 2) * F s

def H4 : Prop :=
  ∀ (N : ℕ) (η : ℂ) (Λ F : ℂ → ℂ), 0 < N →
    (∀ s : ℂ, 1 / 2 < s.re → Λ s = (N : ℂ) ^ ((s - 1/2) / 2) * F s) →
    (∀ x : ℝ, 1 / 2 < x → x < 3 / 2 → Λ x = η * Λ (2 - x)) →
    ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = η * Complex.exp ((Real.log N : ℂ) * (1 - s)) * F (2 - s)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2.H2 := by
  intro arithmetic transport unique remove K _ _ _ E _
  obtain ⟨k,_,W,_,degree,series⟩ := transport K E
  obtain ⟨N,η,Λ,hN,hΛ,values,symmetry⟩ := arithmetic k W
  refine ⟨Real.log N,η,fun F hF eq => remove N η Λ F hN
    (unique N (Module.finrank ℚ K) Λ F hN hΛ hF ?_) symmetry⟩
  intro x hx
  rw [eq x (by simpa using hx),degree,series,values x hx]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R2
