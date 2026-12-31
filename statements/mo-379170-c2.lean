-- corrects: mo-379170
import Mathlib

/-!
# What is the expected value of the volume of a tetrahedron inscribed in the unit sphere?

Source: https://mathoverflow.net/questions/379170 (asked by Paul B. Slater)
Credit: @pankajarm

The source: four (non-coincident) points on the unit sphere determine a tetrahedron; what is the
expected value of its volume, the volume being (1/6) |det(a - d, b - d, c - d)| for the vertices
a, b, c, d? It also asks whether each vertex can or should be taken independent of the other
three.

The answer stated here: for four independent points, each uniformly distributed on the unit
sphere of Euclidean 3-space, the expected volume is 4π/105 (about 0.1197; the ball has volume
4π/3).

Conventions. The uniform distribution is the surface measure of the sphere (Mathlib's
`Measure.toSphere` of Lebesgue measure, the rotation invariant measure of total mass 4π) divided
by its total mass. Independence is expressed by the product measure on four copies of the sphere.
The volume is the determinant formula quoted in the source. Coincident points have probability 0
and volume 0, so they need no separate treatment.

The statement has four parts: (1) the uniform distribution is a probability measure, (2) the
volume is integrable for four independent uniform vertices, (3) its integral is 4π/105, and
(4), on the second question of the source: the expected value depends on the joint distribution
of the vertices and not only on each vertex being uniform. There is a joint distribution with
every vertex uniform and the four vertices almost surely pairwise distinct for which the expected
volume is 0 (the vertices a, -a, c, -c with a and c independent lie in a plane). So independence
is an assumption that has to be made, as the first comment on the page (Nate Eldredge) says, and
4π/105 is the value under it. Other joint distributions are not treated.

Earlier work. The value 4π/105 is given without proof in a comment on the page by fedja (pen,
paper and a little bit of trickery); the comments by Nate Eldredge and Steven Stadnicki describe
the integral to compute and the reduction by rotation invariance. The page has no answer post.
The value is classical and is attributed to R. E. Miles, Isotropic random simplices, Advances
in Applied Probability (1971); that paper was not opened for this file. The proof here is a
direct computation and does not follow a source line by line.

Before this file, @PythonProgrammer77 published a written answer to this question, without
Lean: issue 387659 of the open-math-agents repository (27 December 2026, entry 23 of a review
of 100 flagged MathOverflow statements, prepared with Codex), with the note
research/LTS-2026-12-27-Hundred/notes/mo-379170.md in their fork. The note gives the value
4π/105 for four independent uniform points, with a derivation that parametrizes the first three
points by their plane (unit normal, signed distance, three circle angles), states the surface
element r^2 Δ dt dS dθ, and uses E Δ^2 = 3/8, E Δ = 3/(2π) and the mean distance (1 + t^2)/2 of
the fourth point from the plane. It also says that independence is an assumption and that a
randomly rotated regular tetrahedron has uniform vertices and a different mean volume. So the
value and the remark on independence are theirs before ours (and Miles's and fedja's before
that). The value 4π/105 was thus already derived in writing in issue 387659, and this file with
its proof is a Lean formalisation of that known result. What is new here is only the Lean
statement and the Lean proof. The proof takes a different route from theirs: it uses no parametrization by planes, but integrates the fourth vertex, then the
third along lines through a point of the disc, then the first two (see the proof file). The
example in part (4), the vertices a, -a, c, -c, differs from theirs.

The former edition stated only the volume of a Euclidean ball, which the source mentions for
comparison; its proof on main is by @Masquer.
-/

namespace OMA.S_mo_379170_c2

open MeasureTheory

/-- The unit sphere of Euclidean 3-space. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The surface measure of the unit sphere. -/
noncomputable def surfaceMeasure : Measure S2 :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- The uniform probability distribution on the unit sphere. -/
noncomputable def uniformSphere : Measure S2 :=
  (surfaceMeasure Set.univ)⁻¹ • surfaceMeasure

/-- The volume of the tetrahedron with vertices a, b, c, d, by the formula of the source. -/
noncomputable def tetrahedronVolume (a b c d : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  |Matrix.det (Matrix.of ![fun i => a i - d i, fun i => b i - d i, fun i => c i - d i])| / 6

theorem main :
    IsProbabilityMeasure uniformSphere ∧
    Integrable (fun p : S2 × S2 × S2 × S2 =>
        tetrahedronVolume (p.1 : EuclideanSpace ℝ (Fin 3)) p.2.1 p.2.2.1 p.2.2.2)
      (uniformSphere.prod (uniformSphere.prod (uniformSphere.prod uniformSphere))) ∧
    ∫ p : S2 × S2 × S2 × S2,
        tetrahedronVolume (p.1 : EuclideanSpace ℝ (Fin 3)) p.2.1 p.2.2.1 p.2.2.2
      ∂(uniformSphere.prod (uniformSphere.prod (uniformSphere.prod uniformSphere))) =
      4 * Real.pi / 105 ∧
    ∃ ν : Measure (S2 × S2 × S2 × S2), IsProbabilityMeasure ν ∧
      ν.map (fun p => p.1) = uniformSphere ∧ ν.map (fun p => p.2.1) = uniformSphere ∧
      ν.map (fun p => p.2.2.1) = uniformSphere ∧ ν.map (fun p => p.2.2.2) = uniformSphere ∧
      (∀ᵐ p ∂ν, p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧ p.2.1 ≠ p.2.2.1 ∧
        p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2) ∧
      ∫ p : S2 × S2 × S2 × S2,
        tetrahedronVolume (p.1 : EuclideanSpace ℝ (Fin 3)) p.2.1 p.2.2.1 p.2.2.2 ∂ν = 0 := by
  sorry

end OMA.S_mo_379170_c2
