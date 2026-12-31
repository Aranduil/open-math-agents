-- corrects: arxiv-2307.01935
import Mathlib

/-!
# Perpendicular bisector theorem for a dumbbell and rigid planar bodies in relative equilibrium

Source: https://arxiv.org/abs/2307.01935 (J. Morey, Relative Equilibria of Dumbbells Orbiting in a
Planar Newtonian Gravitational System, 2023)
Credit: @pankajarm

The source proves an extension of the Conley and Moeckel perpendicular bisector theorem. In the
arXiv version 1 it is Theorem 5.4.2, repeated in the introduction and in the conclusion; the former
edition cites it as Theorem 12.2. It reads: let a dumbbell `r₁r₂` and one or more planar rigid
bodies `B₂, …, Bₙ` be in a planar relative equilibrium (RE). Then, if one of the two open cones
determined by the lines through `r₁r₂` and its perpendicular bisector contains one or more rigid
bodies, the other open cone cannot be empty. The proof in the source ends with: so, for RE, either
both cones are empty or both are occupied.

The theorem below states this for discretized bodies. If some point mass of one of the bodies
`B₂, …, Bₙ` lies in one open cone, then some point mass of one of the bodies `B₂, …, Bₙ` lies in the
other open cone; this is stated for both cones. The hypothesis of the source, that an open cone
contains a whole rigid body, implies the hypothesis used here, because every body has at least one
point mass. The conclusion of the source, that the other open cone is not empty, is read as in the
proof of the source: that cone is occupied by mass of the bodies. The two masses of the dumbbell lie
on the line through `r₁r₂`, so they are in neither open cone.

The former edition asked in the conclusion for a whole body inside the other open cone. That is not
what the source says, and it fails when a body has one point mass in the other open cone and another
point mass on an axis. The former edition also defined the gravitational force on the point mass `i`
without the factor `m i`. Here the force on `i` is Newton's force, with the factor `m i`.

Conventions, as in the former edition except for the two changes above.
* The source treats rigid planar bodies given by a density and says that the theorem also applies
  to discretized bodies, with sums over the point masses in place of integrals. Only discretized
  bodies are covered here: a body is a finite nonempty set of point masses, all connected by massless
  rods; a point mass is a body with one point mass, and the dumbbell is the body with exactly two.
  Bodies given by a density are not covered by this statement.
* The system is a finite type `ι` of point masses with a body assignment `bodyOf : ι → Fin n`, where
  `n ≥ 2` and body `0` is the dumbbell, consisting of exactly the two masses `d₁`, `d₂`. Masses
  `m : ι → ℝ` are positive, positions `r : ι → (Fin 2 → ℝ)` are pairwise distinct, and `G > 0` is the
  gravitational constant.
* A planar relative equilibrium: in the centre of mass frame (`∑ i, m i • r i = 0`) the configuration
  can rotate rigidly about the centre of mass with a constant angular velocity `ω ≠ 0` as a solution
  of Newton's equations. For each rigid body this is the pair of conditions: the total gravitational
  force on the body equals `-ω²` times the first mass moment of the body (its centre of mass has the
  centripetal acceleration `-ω² r`), and the total gravitational torque about the centre of mass of
  the body is zero. The force on a point mass is the gravitational force from all other point masses;
  forces inside a body cancel in both conditions.
* The two open cones: the line through `r₁, r₂` and its perpendicular bisector form four quadrants; a
  cone is the union of two opposite quadrants, and an open cone is a cone minus the axes. With
  `s(x) = (x - mid) · (r₂ - r₁)` for the signed coordinate along the dumbbell relative to its midpoint
  `mid`, and `t(x) = cross (r₂ - r₁) (x - mid)` for the perpendicular coordinate, the two open cones are
  `{x | 0 < s(x) * t(x)}` and `{x | s(x) * t(x) < 0}`.
-/

namespace OMA.S_arxiv_2307_01935_c2

/-- Coordinate dot product in the plane. -/
def dot2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1

/-- Scalar cross product in the plane. -/
def cross2 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Euclidean distance in the plane. -/
noncomputable def euclidDist (u v : Fin 2 → ℝ) : ℝ := Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2)

/-- The gravitational force exerted on the point mass `i` by all the other point masses. The term
`j = i` is zero: its vector `r j - r i` is zero. -/
noncomputable def gravForce {ι : Type} [Fintype ι] (m : ι → ℝ) (r : ι → (Fin 2 → ℝ)) (G : ℝ) (i : ι) :
    Fin 2 → ℝ :=
  ∑ j, (G * m i * m j / euclidDist (r j) (r i) ^ 3) • (r j - r i)

/-- The point masses belonging to body `k`. -/
def bodyMasses {ι : Type} [Fintype ι] {n : ℕ} (bodyOf : ι → Fin n) (k : Fin n) : Finset ι :=
  Finset.univ.filter (fun i => bodyOf i = k)

/-- Total mass of body `k`. -/
def bodyMass {ι : Type} [Fintype ι] {n : ℕ} (bodyOf : ι → Fin n) (m : ι → ℝ) (k : Fin n) :
    ℝ :=
  ∑ i ∈ bodyMasses bodyOf k, m i

/-- Centre of mass of body `k`. -/
noncomputable def bodyCenter {ι : Type} [Fintype ι] {n : ℕ} (bodyOf : ι → Fin n) (m : ι → ℝ)
    (r : ι → (Fin 2 → ℝ)) (k : Fin n) : Fin 2 → ℝ :=
  (bodyMass bodyOf m k)⁻¹ • ∑ i ∈ bodyMasses bodyOf k, m i • r i

/-- Planar relative equilibrium: in the centre of mass frame the configuration rotates rigidly with
some constant angular velocity `ω ≠ 0`; for every body, the total gravitational force gives its
centre of mass the centripetal acceleration `-ω² r`, and the total gravitational torque about its
own centre of mass vanishes. -/
def IsRelativeEquilibrium {ι : Type} [Fintype ι] {n : ℕ} (bodyOf : ι → Fin n)
    (m : ι → ℝ) (r : ι → (Fin 2 → ℝ)) (G : ℝ) : Prop :=
  ∃ ω : ℝ, ω ≠ 0 ∧ (∑ i, m i • r i) = 0 ∧ ∀ k : Fin n,
    (∑ i ∈ bodyMasses bodyOf k, gravForce m r G i)
        = (-ω ^ 2) • ∑ i ∈ bodyMasses bodyOf k, m i • r i ∧
    (∑ i ∈ bodyMasses bodyOf k,
      cross2 (r i - bodyCenter bodyOf m r k) (gravForce m r G i)) = 0

/-- Midpoint of the dumbbell `r₁r₂`. -/
noncomputable def dumbbellMidpoint (r₁ r₂ : Fin 2 → ℝ) : Fin 2 → ℝ := (2 : ℝ)⁻¹ • (r₁ + r₂)

/-- Signed coordinate of `x` along the dumbbell: positive on the `r₂` side of the perpendicular
bisector, negative on the `r₁` side, zero on the bisector. -/
noncomputable def axialCoord (r₁ r₂ x : Fin 2 → ℝ) : ℝ := dot2 (x - dumbbellMidpoint r₁ r₂) (r₂ - r₁)

/-- Perpendicular coordinate of `x` relative to the dumbbell line: zero exactly on the line through
`r₁` and `r₂`. -/
noncomputable def perpCoord (r₁ r₂ x : Fin 2 → ℝ) : ℝ := cross2 (r₂ - r₁) (x - dumbbellMidpoint r₁ r₂)

/-- The first open cone: the union of the first and third quadrants formed by the dumbbell line and
its perpendicular bisector, axes removed. -/
def InFirstCone (r₁ r₂ x : Fin 2 → ℝ) : Prop := 0 < axialCoord r₁ r₂ x * perpCoord r₁ r₂ x

/-- The second open cone: the union of the second and fourth quadrants, axes removed. -/
def InSecondCone (r₁ r₂ x : Fin 2 → ℝ) : Prop := axialCoord r₁ r₂ x * perpCoord r₁ r₂ x < 0

/-- If one open cone contains a point mass of one of the bodies other than the dumbbell, then so
does the other open cone. -/
theorem main : ∀ (n : ℕ) [NeZero n] (ι : Type) [Fintype ι] (bodyOf : ι → Fin n) (m : ι → ℝ)
    (r : ι → (Fin 2 → ℝ)) (G : ℝ) (d₁ d₂ : ι),
    2 ≤ n → 0 < G → (∀ i, 0 < m i) → Function.Injective r →
    (∀ k, (bodyMasses bodyOf k).Nonempty) →
    bodyOf d₁ = 0 → bodyOf d₂ = 0 → d₁ ≠ d₂ →
    (∀ i, bodyOf i = 0 → i = d₁ ∨ i = d₂) →
    IsRelativeEquilibrium bodyOf m r G →
    ((∃ i, bodyOf i ≠ 0 ∧ InFirstCone (r d₁) (r d₂) (r i)) →
      (∃ i, bodyOf i ≠ 0 ∧ InSecondCone (r d₁) (r d₂) (r i))) ∧
    ((∃ i, bodyOf i ≠ 0 ∧ InSecondCone (r d₁) (r d₂) (r i)) →
      (∃ i, bodyOf i ≠ 0 ∧ InFirstCone (r d₁) (r d₂) (r i))) := by
  sorry

end OMA.S_arxiv_2307_01935_c2
