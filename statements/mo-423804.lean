import Mathlib

/-!
# Equal particle laws do not determine a synchronous error estimate

Source: https://mathoverflow.net/questions/423804
Question by Fei Cao, CC BY-SA.
Credit: @treybeathard-jpg

At time t, each data triple contains two independent standard real
Gaussians U and V, followed by the common Gaussian noise B_t of
variance t. Independent copies across particles give the product data
law. The first process uses cos(t)U+sin(t)V+B_t; its paired process
uses U+B_t. This pair can be realized for all nonnegative times by
taking a Brownian motion independent of U and V for each particle.

The question compares two bounds from Malrieu's 2001 paper. This
counterexample concerns an inference from the marginal-law bound
alone, including in the presence of common initial data and common
additive Brownian noise. It has different dynamics from the
convex-gradient mean-field system of that paper.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_423804

noncomputable section

abbrev Data := (ℝ × ℝ) × ℝ

def standard : Measure ℝ := gaussianReal 0 1

def pairData (t : ℝ≥0) : Measure Data :=
  (standard.prod standard).prod (gaussianReal 0 t)

def particles (n : ℕ) (t : ℝ≥0) : Measure (Fin n → Data) :=
  Measure.pi (fun _ => pairData t)

def x (t : ℝ≥0) (p : Data) : ℝ :=
  Real.cos (t : ℝ) * p.1.1 + Real.sin (t : ℝ) * p.1.2 + p.2

def y (p : Data) : ℝ := p.1.1 + p.2

def piTime : ℝ≥0 := ⟨Real.pi, Real.pi_pos.le⟩

theorem main :
    (∀ p : Data, x 0 p = y p) ∧
    (∀ (n : ℕ) (t : ℝ≥0),
      (particles n t).map (fun p i => x t (p i)) =
        Measure.pi (fun _ : Fin n => gaussianReal 0 (1+t)) ∧
      (particles n t).map (fun p i => y (p i)) =
        Measure.pi (fun _ : Fin n => gaussianReal 0 (1+t))) ∧
    (∀ (n : ℕ) (i : Fin n),
      (∫ p : Fin n → Data, (x piTime (p i) - y (p i))^2 ∂(particles n piTime)) = 4) ∧
    ¬ ∃ K : ℝ, ∀ (n : ℕ) (i : Fin n) (t : ℝ≥0),
      (∫ p : Fin n → Data, (x t (p i) - y (p i))^2 ∂(particles n t)) ≤ K / n := by
  sorry

end
end OMA.S_mo_423804
