import Mathlib

/-!
# A two-parameter family of plane metrics with explicit geodesics

Source: https://mathoverflow.net/questions/337959
Question by Justin Dieter, CC BY-SA.
Credit: @treybeathard-jpg

The parameter is the center of a compactly supported radial twist.
Each plane metric is the pullback of the Euclidean metric by the
translated twist. The family uses the Gil-Medrano–Michor metric on
the space of Riemannian metrics, also called the Ebin metric.

The geodesic equations in the two natural coordinates have constant
velocity. For a fixed plane metric, the coordinate is the twist of the
point. For the parameter manifold, the coordinate is the center itself.
The equations in the statement use prescribed values and velocities and
hold for all real times. The family is flat on the plane, so the
examples vary as tensor fields in coordinates and are mutually isometric.
-/

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

namespace OMA.S_mo_337959

noncomputable section

abbrev Plane := ℝ × ℝ

def dot (x y : Plane) : ℝ := x.1 * y.1 + x.2 * y.2

def rot (θ : ℝ) (x : Plane) : Plane :=
  (Real.cos θ * x.1 - Real.sin θ * x.2, Real.sin θ * x.1 + Real.cos θ * x.2)

def angle (x : Plane) : ℝ := Real.smoothTransition (1 - dot x x)

def twist (σ : ℝ) (x : Plane) : Plane := rot (σ * angle x) x

def center (σ : ℝ) (a x : Plane) : Plane := a + twist σ (x - a)

def coeff (a x v w : Plane) : ℝ :=
  dot (fderiv ℝ (center 1 a) x v) (fderiv ℝ (center 1 a) x w)

def curve (a x v : Plane) (t : ℝ) : Plane :=
  center (-1) a (center 1 a x + t • fderiv ℝ (center 1 a) x v)

def cross (x y : Plane) : ℝ := x.1 * y.2 - x.2 * y.1

def axis (i : Fin 2) : Plane := if i = 0 then (1, 0) else (0, 1)

def density (a x : Plane) : ℝ :=
  |cross (fderiv ℝ (center 1 a) x (axis 0)) (fderiv ℝ (center 1 a) x (axis 1))|

def frame (a x : Plane) (i : Fin 2) : Plane :=
  fderiv ℝ (center (-1) a) (center 1 a x) (axis i)

def variation (a x u v w : Plane) : ℝ :=
  deriv (fun t : ℝ => coeff (a + t • u) x v w) 0

def traceDensity (a x u v : Plane) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2,
    variation a x u (frame a x i) (frame a x j) *
    variation a x v (frame a x i) (frame a x j)) * density a x

def induced (a u v : Plane) : ℝ := ∫ x : Plane, traceDensity a x u v

theorem main :
    (∀ (a : Plane) (σ : ℝ), ContDiff ℝ ∞ (center σ a) ∧
      ∀ x : Plane, center (-σ) a (center σ a x) = x ∧
        (1 ≤ dot (x - a) (x - a) → center σ a x = x)) ∧
    (ContDiff ℝ ∞ (fun p : Plane × (Plane × (Plane × Plane)) =>
      coeff p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    Topology.IsEmbedding coeff ∧
    (∀ a x v : Plane, v ≠ 0 → 0 < coeff a x v v) ∧
    (∀ a u : Plane, u ≠ 0 → ∃ x : Plane, variation a x u (axis 0) (axis 0) ≠ 0) ∧
    (∀ a u v w : Plane, ∀ c : ℝ,
      induced a u v = induced 0 u v ∧
      induced a u v = induced a v u ∧
      induced a (u + v) w = induced a u w + induced a v w ∧
      induced a (c • u) v = c * induced a u v ∧
      (u ≠ 0 → 0 < induced a u u)) ∧
    (∀ a u : Plane,
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => a + s • u) u t) ∧
      ∀ γ : ℝ → Plane, γ 0 = a → (∀ t : ℝ, HasDerivAt γ u t) →
        γ = fun t : ℝ => a + t • u) ∧
    ∀ a x v : Plane,
      curve a x v 0 = x ∧ HasDerivAt (curve a x v) v 0 ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => center 1 a (curve a x v s))
        (fderiv ℝ (center 1 a) x v) t) ∧
      ∀ γ : ℝ → Plane, γ 0 = x →
        (∀ t : ℝ, HasDerivAt (fun s : ℝ => center 1 a (γ s))
          (fderiv ℝ (center 1 a) x v) t) → γ = curve a x v := by
  sorry

end
end OMA.S_mo_337959
