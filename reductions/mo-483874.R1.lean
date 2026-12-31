import OMAStatements.S_mo_483874

-- Reduction mo-483874.R1 of What is the status of this conjecture on symplectic forms "standard-at-infinity" on $\mathbb{R}^{2n}$?
-- Credit: @adavidzh

namespace OMA.R_mo_483874_R1
open OMA.S_mo_483874
open ContinuousAlternatingMap
open scoped BigOperators Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 3 ≤ n →
      ∀ form : PhaseSpace n → PhaseSpace n [⋀^Fin 2]→L[ℝ] ℝ,
        ContDiff ℝ ∞ form →
        (∀ x, extDeriv form x = 0) →
        (∀ x v, (∀ w, form x ![v, w] = 0) → v = 0) →
        (∃ K : Set (PhaseSpace n), IsCompact K ∧
          ∀ x ∉ K, ∀ v w, form x ![v, w] = standard v w) →
        ∃ e : Diffeomorph (𝓘(ℝ, PhaseSpace n)) (𝓘(ℝ, PhaseSpace n))
            (PhaseSpace n) (PhaseSpace n) ∞,
          ∀ x v w, form x ![v, w] =
            standard (fderiv ℝ (fun z => e z) x v) (fderiv ℝ (fun z => e z) x w)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 3 ≤ n →
      ∀ form : PhaseSpace n → PhaseSpace n [⋀^Fin 2]→L[ℝ] ℝ,
        ContDiff ℝ ∞ form →
        (∀ x, extDeriv form x = 0) →
        (∀ x v, (∀ w, form x ![v, w] = 0) → v = 0) →
        (∃ K : Set (PhaseSpace n), IsCompact K ∧
          ∀ x ∉ K, ∀ v w, form x ![v, w] = standard v w) →
        ∃ e : Diffeomorph (𝓘(ℝ, PhaseSpace n)) (𝓘(ℝ, PhaseSpace n))
            (PhaseSpace n) (PhaseSpace n) ∞,
          ∀ x v w, form x ![v, w] =
            standard (fderiv ℝ (fun z => e z) x v) (fderiv ℝ (fun z => e z) x w)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_483874.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_mo_483874_R1
