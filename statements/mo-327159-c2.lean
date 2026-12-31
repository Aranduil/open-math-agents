-- corrects: mo-327159
import Mathlib

/-!
# Intersection of two quadrics in real projective 5-space

Source: https://mathoverflow.net/questions/327159
Credit: @pankajarm

The source considers the intersection `X` of the two real quadrics
`x₁ y₁ - x₂ y₂ - z₁² + z₂² = 0` and `x₂ y₁ + x₁ y₂ - 2 z₁ z₂ = 0` in the real projective space `ℝP⁵` with
homogeneous coordinates `[x₁ : x₂ : y₁ : y₂ : z₁ : z₂]`. It asks for an algorithmic way, a rule that reads the
topology off the equations, to see that `X` is isomorphic to `ℝP³`. The problem text counts as a solution a
proof that identifies `X`, which confirms or corrects the asserted `ℝP³`.

Answer: `X` is the lens space `L(4,1)`, the quotient of the unit sphere `S³` of `ℂ²` by multiplication with the
fourth roots of unity. It is not `ℝP³`, the quotient of `S³` by `±1`, so the assertion in the source has to be
corrected. The theorem below states the following.

* Identification: there is a homeomorphism from `L(4,1)` onto `X`, given by the explicit formula
  `[a, b] ↦ [Re a² : Im a² : Re b² : Im b² : Re ab : Im ab]`.
* Correction: there is no homeomorphism from `X` to `ℝP³`. The source does not say in which category it means
  the word isomorphic. A diffeomorphism or an isomorphism of real algebraic varieties is in particular a
  homeomorphism, so the assertion fails in each of these categories.
* A rule that reads this off the equations: the two equations are the real and the imaginary part of the one
  complex equation `u v - w² = 0` with `u = x₁ + i x₂`, `v = y₁ + i y₂`, `w = z₁ + i z₂`. For every symmetric
  complex `3 × 3` matrix `A` with `det A ≠ 0`, the intersection in `ℝP⁵` of the two real quadrics
  `Re (ζᵀ A ζ) = 0` and `Im (ζᵀ A ζ) = 0`, `ζ = (u, v, w)`, is homeomorphic to `L(4,1)` and is not homeomorphic
  to `ℝP³`. So for such a pair of quadrics one has to compute one determinant only. The pair of the source is
  the case where `ζᵀ A ζ = u v - w²`, with determinant `1/4`.

The former edition only stated that the two real equations are the real and the imaginary part of
`(x₁ + i x₂)(y₁ + i y₂) = (z₁ + i z₂)²`. The set `X`, projective space and any identification of `X` did not
occur in it.

Scope. The rule covers the pairs of real quadrics in `ℝP⁵` that are the real and imaginary part of one
nondegenerate complex quadratic form in three variables. It is not a classification of all intersections of
two real quadrics, which the problem text mentions as a preference only. The identification is topological; the
homeomorphism is given by the polynomial formula above, but its smoothness is not part of the theorem.

Conventions. `ℝPⁿ` is Mathlib's projectivization of `ℝⁿ⁺¹` with the quotient topology from the nonzero vectors,
subsets of it carry the subspace topology, and `L(4,1)` carries the quotient topology from the sphere.
The vanishing of a homogeneous polynomial at a point of `ℝP⁵` is tested on the representative vector `p.rep`;
since the polynomials are homogeneous this does not depend on the representative. The coordinates
`x₁, x₂, y₁, y₂, z₁, z₂` are numbered `0, 1, 2, 3, 4, 5`.

Earlier work. PythonProgrammer77 (with Codex) posted a written answer to this question on 2026-12-27,
before this edition was written, so that answer came first
(github.com/PythonProgrammer77/open-math-agents/blob/97f239b39128/research/LTS-2026-12-27-ThreeHundred/notes/mo-327159.md).
The answer gives the following. The real projectivization of the cone xy = z^2 is the lens space
L(4,1), through (u, v) to the class of (u^2, v^2, uv) on S^3, so its fundamental group has order
four and it is not RP^3. It has no Lean proof; this edition claims only its Lean proof.
-/

namespace OMA.S_mo_327159_c2

/-- Real projective space `ℝPⁿ`: the lines through the origin of `ℝⁿ⁺¹`. -/
abbrev RP (n : ℕ) : Type := Projectivization ℝ (Fin (n + 1) → ℝ)

/-- The quotient topology on `ℝPⁿ`, as a quotient of the space of nonzero vectors of `ℝⁿ⁺¹`. -/
instance (n : ℕ) : TopologicalSpace (RP n) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℝ (Fin (n + 1) → ℝ))))

/-- The intersection `X` of the two quadrics of the source in `ℝP⁵`. -/
def X : Set (RP 5) :=
  {p | p.rep 0 * p.rep 2 - p.rep 1 * p.rep 3 - p.rep 4 ^ 2 + p.rep 5 ^ 2 = 0 ∧
    p.rep 1 * p.rep 2 + p.rep 0 * p.rep 3 - 2 * p.rep 4 * p.rep 5 = 0}

/-- The unit sphere `S³` of `ℂ²`. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- Two points of `S³` are equivalent when they differ by multiplication with a fourth root of unity. -/
def lensSetoid : Setoid S3 where
  r p q := ∃ c : ℂ, c ^ 4 = 1 ∧ (q : EuclideanSpace ℂ (Fin 2)) = c • (p : EuclideanSpace ℂ (Fin 2))
  iseqv :=
    { refl := fun p => ⟨1, by simp, by simp⟩
      symm := by
        rintro p q ⟨c, hc, h⟩
        have h0 : c ≠ 0 := by
          rintro rfl
          simp at hc
        exact ⟨c⁻¹, by simp [hc], by rw [h, smul_smul, inv_mul_cancel₀ h0, one_smul]⟩
      trans := by
        rintro p q r ⟨c, hc, h⟩ ⟨d, hd, h'⟩
        exact ⟨d * c, by rw [mul_pow, hc, hd, one_mul], by rw [h', h, smul_smul]⟩ }

/-- The lens space `L(4,1)`: the quotient of `S³ ⊂ ℂ²` by `(a, b) ~ (c a, c b)` for `c⁴ = 1`, with the
quotient topology. -/
abbrev Lens41 : Type := Quotient lensSetoid

/-- The vector `(u, v, w) = (x₁ + i x₂, y₁ + i y₂, z₁ + i z₂)` of `ℂ³` for a vector of `ℝ⁶`. -/
noncomputable def toC (x : Fin 6 → ℝ) : Fin 3 → ℂ :=
  ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩]

/-- For a complex `3 × 3` matrix `A`: the intersection in `ℝP⁵` of the two real quadrics `Re (ζᵀ A ζ) = 0` and
`Im (ζᵀ A ζ) = 0`, where `ζ = (x₁ + i x₂, y₁ + i y₂, z₁ + i z₂)`. -/
def quadricPair (A : Matrix (Fin 3) (Fin 3) ℂ) : Set (RP 5) :=
  {p | (∑ j, ∑ k, toC p.rep j * A j k * toC p.rep k).re = 0 ∧
    (∑ j, ∑ k, toC p.rep j * A j k * toC p.rep k).im = 0}

/-- The intersection `X` of the two quadrics is the lens space `L(4,1)`, by an explicit homeomorphism, and not
`ℝP³`. The same holds for the real and imaginary part of each nondegenerate complex quadratic form in three
variables, and `X` is the case of the form `u v - w²`. -/
theorem main :
    (∃ h : Lens41 ≃ₜ X, ∀ s : S3, ∃ hne,
      (h (Quotient.mk lensSetoid s) : RP 5) = Projectivization.mk ℝ
        ![(s.1 0 ^ 2).re, (s.1 0 ^ 2).im, (s.1 1 ^ 2).re, (s.1 1 ^ 2).im,
          (s.1 0 * s.1 1).re, (s.1 0 * s.1 1).im] hne) ∧
    IsEmpty (X ≃ₜ RP 3) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℂ, A.IsSymm → A.det ≠ 0 →
      Nonempty (Lens41 ≃ₜ quadricPair A) ∧ IsEmpty (quadricPair A ≃ₜ RP 3)) ∧
    (X = quadricPair !![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, -1] ∧
      (!![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℂ).det = 1 / 4) := by
  sorry

end OMA.S_mo_327159_c2
