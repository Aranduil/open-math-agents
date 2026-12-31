import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Root problem by @Hennyrick.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/412811
/-!
Test the joint transcendence degree of at most q samples over the rationals.
One q for the lift suffices. No field of definition, polynomial readings
or degrees enter H1. A single point may carry transcendental constants
shared by all the samples, so one should not force q = 1.

H2 is purely algebraic. If the readings escape every countable list
of equations, select one sample at a time, algebraically independent
over the coefficients and all previous readings. These samples force
joint rank at least q times the number of readings. Finding a regular
detected lift with a strict deficit is the remaining geometric question.
-/
open OMA.S_wp_hodge_conjecture MvPolynomial Set
open scoped Classical ENat
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 2 ≤ k → k + 2 ≤ d → k + 2 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (¬ ∃ (Y₀ : Set (HSpace n)), Y₀ ⊆ X ∧ ProjAlg n Y₀ ∧
    ∃ (e : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ), f.IsHomogeneous e ∧
      (∃ L' : Fin (k + 2) → Fin (n + 1) → ℂ,
        ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y₀ →
          MvPolynomial.eval z f ≠ 0 ∨ ∃ q : Fin (k + 2), (∑ i : Fin (n + 1), L' q i * z i) ≠ 0) ∧
      ∃ a : Chain (2 * k) (HSpace n),
        ChainIn (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
          MvPolynomial.eval w f = 0}) a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 2) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 →
    (∀ b : Chain (2*k+1) (HSpace n), ChainIn X b → L (boundary (2*k) b) = 0) →
    ∀ ψ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, (∀ a, IsCycle a → ψ a = L a) →
    ∃ s : Simplex (2*k) (HSpace n),
      ψ (Finsupp.single s 1) ≠ 0 ∧ (∀ t, s t ∈ X) ∧
      ∃ z : BarySimplex (2*k) → Fin (n+1) → ℂ,
        (∀ t, z t ≠ 0 ∧ projPt (z t) = s t) ∧
        (∀ i, Continuous (fun t => z t i)) ∧
        (∃ D : Set (BarySimplex (2*k)), Dense D ∧ ∀ x ∈ D, ∀ y ∈ D,
          ∃ γ : ℝ → BarySimplex (2*k), Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
            ∀ i, AnalyticOnNhd ℝ (fun u => z (γ u) i) Set.univ) ∧
        ∃ (E : Set (BarySimplex (2*k))) (q : ℕ), ¬ IsMeagre E ∧
          ∀ U : Finset (BarySimplex (2*k)), (↑U : Set (BarySimplex (2*k))) ⊆ E →
            U.card ≤ q → (AlgebraicIndependent.matroid ℚ ℂ).eRk
              (⋃ t ∈ (↑U : Set (BarySimplex (2*k))), Set.range (z t)) < ↑(q * (k+2))

def H2 : Prop :=
  ∀ (T : Type) (m r : ℕ) (z : T → Fin m → ℂ) (E : Set T) (q : ℕ),
    (∀ U : Finset T, (↑U : Set T) ⊆ E → U.card ≤ q →
      (AlgebraicIndependent.matroid ℚ ℂ).eRk
        (⋃ t ∈ (↑U : Set T), range (z t)) < ↑(q * r)) →
    ∀ g : MvPolynomial (Fin r) ℂ →ₐ[ℂ] Algebra.adjoin ℂ (range (fun i t => z t i)),
      ∃ p : ℕ → MvPolynomial (Fin r) ℂ, (∀ j, p j ≠ 0) ∧
        ∀ t ∈ E, ∃ j, (g (p j)).val t = 0

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro geom transfer n d X hX k hk hd hn c hc hs hz hp hno hsmall L hL hb ψ hψ
  obtain ⟨s, det, hin, z, lift, cont, arcs, E, q, big, bound⟩ :=
    geom n d X hX k hk hd hn c hc hs hz hp hno hsmall L hL hb ψ hψ
  refine ⟨s, det, hin, z, lift, cont, arcs, fun g => ?_⟩
  obtain ⟨p, pn, vanish⟩ := transfer _ _ _ z E q bound g
  exact ⟨p, pn, fun small => big (small.mono (fun _ h => vanish _ h))⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
