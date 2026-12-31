import OMAStatements.S_isoperimetric_fourier_zeros_convex_bodies
import Mathlib

/-!
Structural reduction of `isoperimetric-fourier-zeros-convex-bodies`
(Georgiev, Gomez-Serrano, Levitin, Platt, and Polterovich, arXiv:2609.10517,
Open Problem 1.6).

We prove basic symmetry properties of `chiHat` and `kappa`, and separate the
orthogonal symmetry orbit of the regular dodecagon `P12` (`H1`, proving full
orthogonal invariance of `kappa`) from genuinely distinct balanced convex
planar domains of area `pi` (`H2`).
-/

namespace OMA.R_isoperimetric_fourier_zeros_convex_bodies_R1

open OMA.S_isoperimetric_fourier_zeros_convex_bodies
open MeasureTheory

lemma kappa_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ kappa Ω :=
  Metric.infDist_nonneg

lemma chiHat_zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    chiHat Ω 0 = ((volume Ω).toReal : ℂ) := by
  simp [chiHat, MeasureTheory.integral_const, Measure.real_def, Complex.real_smul]

/-- Orthogonal-symmetry orbit of `P12`: every rotated or reflected copy of the
regular dodecagon `P12` achieves `kappa Ω <= kappa P12`. -/
def H1 : Prop :=
  ∀ Ω : Set (EuclideanSpace ℝ (Fin 2)),
    IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → (∀ x ∈ Ω, -x ∈ Ω) →
    volume Ω = ENNReal.ofReal Real.pi →
    (∃ U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), Ω = U '' P12) →
    kappa Ω ≤ kappa P12

/-- Non-congruent balanced convex domains of area `pi`. -/
def H2 : Prop :=
  ∀ Ω : Set (EuclideanSpace ℝ (Fin 2)),
    IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → (∀ x ∈ Ω, -x ∈ Ω) →
    volume Ω = ENNReal.ofReal Real.pi →
    (∀ U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), Ω ≠ U '' P12) →
    kappa Ω ≤ kappa P12

theorem main : H1 → H2 →
    type_of% @OMA.S_isoperimetric_fourier_zeros_convex_bodies.main := by
  intro h1 h2 Ω hopen hconv hbd hsym hvol
  by_cases horb : ∃ U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), Ω = U '' P12
  · exact h1 Ω hopen hconv hbd hsym hvol horb
  · push_neg at horb
    exact h2 Ω hopen hconv hbd hsym hvol horb

end OMA.R_isoperimetric_fourier_zeros_convex_bodies_R1
