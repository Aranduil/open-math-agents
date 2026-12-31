-- corrects: arxiv-2501.03025
import Mathlib

/-!
# Which convex cones allow factorizations to be normalized, and what this means for extensions of polytopes

Source: https://arxiv.org/abs/2501.03025 (Adam Brown, Kanstantsin Pashkovich and Levent Tunçel, Normalizations of
factorizations over convex cones and their effects on extension complexity). Numbers are those of version 2.

The problem text on the site: "Which convex cones guarantee that factorizations over them can be normalized, and how
does this affect the extension complexity of polytopes over such cones?", with "To normalize a factorization means to
guarantee that the norms of the vectors in the factorization are bounded in terms of the input and a constant that
depends on the cone."

Let C be a regular cone (closed, convex, pointed, with nonempty interior) in a Euclidean space, with dual cone C*. It
allows normalization with constant c (`Normalizable`) if all compact sets A in C and B in C* with ⟨a, b⟩ ≤ Δ for a in
A, b in B, where Δ > 0, can be replaced by copies in C and C* with the same products and with vectors of norm at most
c √Δ.

What is stated here (`main`), for every regular cone C:
* (Theorem 2 of the paper, with the same constant.) If C allows normalization with constant c, then the replacement
  can be made by an automorphism L of C and the inverse adjoint of L on C*.
* (Which cones.) C allows normalization with some constant if and only if there is a compact set K in the interior of
  C such that every interior point is moved into K by an automorphism of C. Such cones are called quasi-homogeneous
  (Kac and Vinberg, Quasi-homogeneous cones, Math. Notes 1 (1967), 231-235); they need not be homogeneous.
* (Homogeneous cones, Theorems 6 and 8 of the paper without their constants.) If the automorphisms act transitively on
  the interior, then C allows normalization. The orthants and the cones of positive semidefinite matrices are of this
  kind.
* (A cone that does not.) The cone over a square in three dimensions does not allow normalization with any constant.
  So a polyhedral cone can fail, as well as the cone over a half disc of Example 9.
* (Extensions.) Let C be of dimension n and allow normalization with constant c. If every set X of vertices of the
  d-dimensional cube has a factorization over C of the slacks of the polytope conv X (`HasExtension`), then 2^(2^d) ≤
  (2^d (2 ⌈4 n d c² (n + d + 1)⌉ + 1)^n + 1)^(n + d + 1).
* (The consequence drawn in Section 4 of the paper.) If n and c grow at most polynomially in d, then for all large d
  some 0/1 polytope in dimension d has no factorization over such a cone.

The second point is not in the paper, which proves that symmetric and homogeneous cones allow normalization (Theorems
6 and 8), gives one cone that does not (Example 9), and names the general question as its aim. The notion of a
quasi-homogeneous cone is known, see above; new is that it is the exact condition for normalization. The first and the
third point and the last two are the paper's. The proof of the first follows the paper; for the others the determinant
of n vectors is used instead of self-concordant barriers, and the inequalities "x differs from v in at least one
place" instead of all facets of the polytope. The counting argument goes back to Rothvoß (2011), and to Briët, Dadush
and Pokutta (2013) for positive semidefinite cones; for that cone it is also in the public Lean library
ZIB-IOL/lemmata (entry ZeroOnePSD).

On `HasExtension`: for n ≥ 1, factorizing the slacks of all valid inequalities is the same as factorizing those of the
facets and the constant ones (by Farkas' lemma), so the last points are not weaker than the paper's. A factorization
gives conv X as a projection of a slice of C. The converse needs a strict feasibility condition (Gouveia, Parrilo and
Thomas 2013), so the statement speaks of factorizations and not of slices, as Section 4 of the paper does.

The paper prints the bound on the norms as c Δ, with Δ the largest product. This cannot hold for any cone of positive
dimension: if A and B are multiplied by t, then Δ is multiplied by t², and for small t the products of the new vectors
would be too small. The bound c √Δ is used here. For the same reason Δ is any positive bound for the products and not
their supremum, which may be 0.

The parent statement arxiv-2501.03025 (@kaceymon; merged proofs in pull requests 205928, 258174, 187222 and 198336) is
Lemma 1 of the paper, that maps which preserve the products are linear on spanning sets. Issue 197703 (@CydeWeys, 5
December 2026) points out that this is a lemma of the paper and not the question.

Not stated: the values of the constants in Theorems 6 and 8 of the paper (in terms of the Carathéodory number and of
the parameter of a self-concordant barrier), and the corresponding bound for cyclic polytopes.
-/

namespace OMA.S_arxiv_2501_03025_c2

open scoped RealInnerProductSpace

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cone is pointed and has interior points; closed and convex it is as a `ProperCone`. -/
def IsRegular (C : ProperCone ℝ E) : Prop :=
  (∀ x ∈ C, -x ∈ C → x = 0) ∧ (interior (C : Set E)).Nonempty

/-- The dual cone. -/
def dual (C : ProperCone ℝ E) : Set E := {y | ∀ x ∈ C, 0 ≤ ⟪x, y⟫}

/-- The cone allows factorizations to be normalized with constant `c`. -/
def Normalizable (C : ProperCone ℝ E) (c : ℝ) : Prop :=
  ∀ (Δ : ℝ) (A B : Set E), 0 < Δ → IsCompact A → IsCompact B → A ⊆ C → B ⊆ dual C → (∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫ ≤ Δ) →
    ∃ g q : E → E, Set.InjOn g A ∧ Set.InjOn q B ∧ (∀ a ∈ A, ∀ b ∈ B, ⟪g a, q b⟫ = ⟪a, b⟫) ∧
      (∀ a ∈ A, g a ∈ C ∧ ‖g a‖ ≤ c * √Δ) ∧ (∀ b ∈ B, q b ∈ dual C ∧ ‖q b‖ ≤ c * √Δ)

/-- A linear automorphism of the cone. -/
def IsAut (C : ProperCone ℝ E) (L : E ≃ₗ[ℝ] E) : Prop := L '' (C : Set E) = C

/-- The automorphisms move every interior point into one compact set of interior points. -/
def Cocompact (C : ProperCone ℝ E) : Prop :=
  ∃ K : Set E, IsCompact K ∧ K ⊆ interior (C : Set E) ∧ ∀ x ∈ interior (C : Set E), ∃ L, IsAut C L ∧ L x ∈ K

/-- The cone is homogeneous: the automorphisms act transitively on the interior. -/
def Homogeneous (C : ProperCone ℝ E) : Prop :=
  ∀ x ∈ interior (C : Set E), ∀ y ∈ interior (C : Set E), ∃ L, IsAut C L ∧ L x = y

/-- A vertex of the cube as a point. -/
def vertex {d : ℕ} (x : Fin d → Bool) (i : Fin d) : ℝ := if x i then 1 else 0

/-- The slacks of the polytope spanned by the vertices in `X` factorize over the cone: for the vertices `x` in `X` and
all inequalities `0 ≤ ∑ i, u i * x i + t` that hold on `X` there are vectors in the cone and in the dual cone whose
products are the slacks. -/
def HasExtension (C : ProperCone ℝ E) {d : ℕ} (X : Set (Fin d → Bool)) : Prop :=
  ∃ (a : (Fin d → Bool) → E) (b : (Fin d → ℝ) × ℝ → E), (∀ x ∈ X, a x ∈ C) ∧
    ∀ u t, (∀ x ∈ X, 0 ≤ ∑ i, u i * vertex x i + t) →
      b (u, t) ∈ dual C ∧ ∀ x ∈ X, ⟪a x, b (u, t)⟫ = ∑ i, u i * vertex x i + t
end

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ProperCone ℝ E),
      IsRegular C →
      -- normalization can be done by automorphisms
      (∀ c, Normalizable C c → ∀ (Δ : ℝ) (A B : Set E), 0 < Δ → IsCompact A → IsCompact B → A ⊆ C → B ⊆ dual C →
        (∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫ ≤ Δ) → ∃ L, IsAut C L ∧ (∀ a ∈ A, ‖L a‖ ≤ c * √Δ) ∧
          ∀ b ∈ B, LinearMap.adjoint (L.symm : E →ₗ[ℝ] E) b ∈ dual C ∧ ‖LinearMap.adjoint (L.symm : E →ₗ[ℝ] E) b‖ ≤ c * √Δ) ∧
      -- which cones allow normalization
      ((∃ c, Normalizable C c) ↔ Cocompact C) ∧
      (Homogeneous C → ∃ c, Normalizable C c) ∧
      -- factorizations of all 0/1 polytopes of dimension `d`
      ∀ c, Normalizable C c → ∀ d : ℕ, (∀ X : Set (Fin d → Bool), HasExtension C X) →
        2 ^ 2 ^ d ≤ (2 ^ d * (2 * ⌈4 * Module.finrank ℝ E * d * c ^ 2 * (Module.finrank ℝ E + d + 1)⌉₊ + 1) ^
          Module.finrank ℝ E + 1) ^ (Module.finrank ℝ E + d + 1)) ∧
    -- the cone over a square
    (∃ C : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)), (∀ x, x ∈ C ↔ |x 0| ≤ x 2 ∧ |x 1| ≤ x 2) ∧ IsRegular C ∧
      ∀ c, ¬ Normalizable C c) ∧
    -- polynomially many dimensions and a polynomial constant are not enough for all 0/1 polytopes
    (∀ k : ℕ, ∀ᶠ d : ℕ in Filter.atTop, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (C : ProperCone ℝ E), IsRegular C → Module.finrank ℝ E ≤ d ^ k → ∀ c : ℝ, |c| ≤ (d : ℝ) ^ k →
        Normalizable C c → ∃ X : Set (Fin d → Bool), ¬ HasExtension C X) := by
  sorry

end OMA.S_arxiv_2501_03025_c2
