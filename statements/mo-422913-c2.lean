-- corrects: mo-422913
import Mathlib

/-!
# The intersection of all maximal abelian subalgebras containing `x` is the centre of the centralizer of `x`

Source: https://mathoverflow.net/questions/422913
Credit: @pankajarm

Let `𝔤` be a compact simple real Lie algebra and `x ∈ 𝔤`. The source asks what the intersection of
all maximal abelian subalgebras of `𝔤` containing `x` is. The answer, given without proof by
Friedrich Knop in a comment on the source page (20 May 2022), is: the centre of the centralizer of `x`.

The theorem states, writing `T(x)` for this intersection (`maxAbelianInter`) and `𝔠(x)` for the
centralizer `{z | [x, z] = 0}`:

* **The question.** Let `𝔤` be a finite-dimensional, simple, compact real Lie algebra and let `x ∈ 𝔤`
  be any element (regular, singular or `0`). Then some maximal abelian subalgebra contains `x`, so
  the intersection is over a nonempty family, and `T(x)` is the centre of `𝔠(x)`. Equivalently,
  `y ∈ T(x)` if and only if `y` commutes with everything that commutes with `x`. In terms of roots:
  if `𝔱` is any maximal abelian subalgebra containing `x`, then `T(x)` consists of the `y ∈ 𝔱` such
  that every root of `𝔱` that vanishes at `x` also vanishes at `y`. For `x = 0` the intersection
  is `0`.
* **Compactness.** For a finite-dimensional simple real Lie algebra, the notion of compactness used
  here is equivalent to the Killing form being negative definite.
* **The general case.** Over every field, for every Lie algebra (in particular every
  finite-dimensional one) and every `x`, some maximal abelian subalgebra contains `x`, and `T(x)` is
  the centre of `𝔠(x)`, i.e. the set of `y` that commute with everything that commutes with `x`.
* **The example of the source.** `𝔰𝔬(3)` (real skew-symmetric `3 × 3` matrices with the commutator,
  that is, `ℝ³` with the cross product) is simple and compact, and for `x ≠ 0` the only maximal
  abelian subalgebra containing `x` is the line `ℝ x`, so `T(x) = ℝ x`.

Conventions. A real Lie algebra is the Lie algebra of a compact Lie group exactly when it is
finite-dimensional and has an inner product `B` that is invariant, `B([z, u], v) = -B(u, [z, v])`;
this is the definition of `CompactType` below. (Lie groups themselves do not occur in the
statement.) A maximal abelian subalgebra is an abelian Lie subalgebra that is not contained in a
larger one. A root of `𝔱` is a nonzero real-linear map `β : 𝔱 → ℂ` for which there is a nonzero
`w` in the complexification `ℂ ⊗ 𝔤` with `[h, w] = β(h) w` for all `h ∈ 𝔱`.

Further comments on the source page describe `T(x)` for `𝔰𝔲(n)` and `𝔰𝔬(n)` (YCor) and through the
faces of a Weyl chamber (user473423). These are not stated separately. The description by roots
above is of the same kind: for a diagonal `x` in `𝔰𝔲(n)` the roots are the differences of diagonal
entries, and it says that `y` is diagonal with `y_i = y_j` whenever `x_i = x_j`, as in the comment.

The former edition stated only the example: for real skew-symmetric `3 × 3` matrices with `X ≠ 0`,
`X * Y = Y * X` if and only if `Y` is a multiple of `X`. It had no general Lie algebra, no maximal
abelian subalgebra and no intersection, and so did not answer the question.

Earlier work. PythonProgrammer77 (with Codex) posted a written answer to this question on 2026-12-27,
before this edition was written, so that answer came first
(github.com/PythonProgrammer77/open-math-agents/blob/5db25cb61417/research/LTS-2026-12-27-ThreeHundred/notes/mo-422913.md).
The answer gives the following. The intersection of all maximal abelian subalgebras containing x is
the centre of the centralizer of x, for every finite-dimensional Lie algebra. It has no Lean proof;
this edition claims only its Lean proof.
-/

namespace OMA.S_mo_422913_c2

open scoped TensorProduct

universe u v

section general

variable (K : Type u) {g : Type v} [Field K] [LieRing g] [LieAlgebra K g]

/-- `t` is a maximal abelian subalgebra: it is abelian, and no abelian subalgebra is larger. -/
def IsMaxAbelian (t : LieSubalgebra K g) : Prop :=
  Maximal (fun s : LieSubalgebra K g => IsLieAbelian s) t

/-- The intersection of all maximal abelian subalgebras that contain `x`. -/
def maxAbelianInter (x : g) : LieSubalgebra K g :=
  sInf {t : LieSubalgebra K g | IsMaxAbelian K t ∧ x ∈ t}

/-- The centralizer `{z | [x, z] = 0}` of `x`, as a Lie subalgebra. -/
def centralizer (x : g) : LieSubalgebra K g where
  carrier := {z | ⁅x, z⁆ = 0}
  add_mem' {a b} (ha : ⁅x, a⁆ = 0) (hb : ⁅x, b⁆ = 0) := by
    change ⁅x, a + b⁆ = 0
    rw [lie_add, ha, hb, add_zero]
  zero_mem' := lie_zero x
  smul_mem' c a (ha : ⁅x, a⁆ = 0) := by
    change ⁅x, c • a⁆ = 0
    rw [lie_smul, ha, smul_zero]
  lie_mem' {a b} (ha : ⁅x, a⁆ = 0) (hb : ⁅x, b⁆ = 0) := by
    change ⁅x, ⁅a, b⁆⁆ = 0
    rw [leibniz_lie, ha, hb, zero_lie, lie_zero, add_zero]

/-- The centre of the centralizer of `x`, as a subset of `g`. -/
def centerOfCentralizer (x : g) : Set g :=
  Subtype.val '' (LieAlgebra.center K (centralizer K x) : Set (centralizer K x))

end general

section real

variable (g : Type v) [LieRing g] [LieAlgebra ℝ g]

/-- `g` has an invariant inner product: a symmetric positive definite bilinear form `B` with
`B [z, u] v = - B u [z, v]`. For finite-dimensional `g` this says that `g` is compact, i.e. the Lie
algebra of a compact Lie group. -/
def CompactType : Prop :=
  ∃ B : LinearMap.BilinForm ℝ g,
    (∀ u v, B u v = B v u) ∧ (∀ u, u ≠ 0 → 0 < B u u) ∧ (∀ z u v : g, B ⁅z, u⁆ v = -B u ⁅z, v⁆)

variable {g}

/-- `β` is a root of the subalgebra `t`: a nonzero real-linear map `t → ℂ` that is the weight of
some nonzero vector `w` of the complexification of `g`. -/
def IsRoot (t : LieSubalgebra ℝ g) (β : t →ₗ[ℝ] ℂ) : Prop :=
  β ≠ 0 ∧ ∃ w : ℂ ⊗[ℝ] g, w ≠ 0 ∧ ∀ h : t, ⁅(1 : ℂ) ⊗ₜ[ℝ] (h : g), w⁆ = β h • w

end real

/-- The commutator bracket `[X, Y] = X * Y - Y * X` on `3 × 3` matrices (Mathlib's
`LieRing.ofAssociativeRing`). -/
local instance matLieRing : LieRing (Matrix (Fin 3) (Fin 3) ℝ) := LieRing.ofAssociativeRing

/-- `𝔰𝔬(3)`: the real skew-symmetric `3 × 3` matrices with the commutator bracket. -/
abbrev so3 : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) := LieAlgebra.Orthogonal.so (Fin 3) ℝ

theorem main :
    /- the question: compact simple real Lie algebras, every `x` -/
    (∀ (g : Type v) [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSimple ℝ g],
      CompactType g →
        (∀ x : g,
          (∃ t : LieSubalgebra ℝ g, IsMaxAbelian ℝ t ∧ x ∈ t) ∧
          (maxAbelianInter ℝ x : Set g) = centerOfCentralizer ℝ x ∧
          (∀ y : g, y ∈ maxAbelianInter ℝ x ↔ ∀ z : g, ⁅x, z⁆ = 0 → ⁅y, z⁆ = 0) ∧
          (∀ (t : LieSubalgebra ℝ g) (hx : x ∈ t), IsMaxAbelian ℝ t →
            ∀ y : g, y ∈ maxAbelianInter ℝ x ↔
              ∃ hy : y ∈ t, ∀ β : t →ₗ[ℝ] ℂ, IsRoot t β → β ⟨x, hx⟩ = 0 → β ⟨y, hy⟩ = 0)) ∧
        maxAbelianInter ℝ (0 : g) = ⊥) ∧
    /- compactness is negative definiteness of the Killing form -/
    (∀ (g : Type v) [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSimple ℝ g],
      CompactType g ↔ ∀ z : g, z ≠ 0 → killingForm ℝ g z z < 0) ∧
    /- every Lie algebra over every field, every `x` -/
    (∀ (K : Type u) (g : Type v) [Field K] [LieRing g] [LieAlgebra K g] (x : g),
      (∃ t : LieSubalgebra K g, IsMaxAbelian K t ∧ x ∈ t) ∧
      (maxAbelianInter K x : Set g) = centerOfCentralizer K x ∧
      (∀ y : g, y ∈ maxAbelianInter K x ↔ ∀ z : g, ⁅x, z⁆ = 0 → ⁅y, z⁆ = 0)) ∧
    /- the example `𝔰𝔬(3)` -/
    (LieAlgebra.IsSimple ℝ so3 ∧ CompactType so3 ∧
      ∀ x : so3, x ≠ 0 →
        (∀ t : LieSubalgebra ℝ so3,
          (IsMaxAbelian ℝ t ∧ x ∈ t) ↔ t.toSubmodule = Submodule.span ℝ {x}) ∧
        (maxAbelianInter ℝ x).toSubmodule = Submodule.span ℝ {x}) := by
  sorry

end OMA.S_mo_422913_c2
