-- corrects: arxiv-2608.30571
import Mathlib

/-!
# When two quadratic (in)equalities have no common solution (Wang, Sheu, Nguyen)

Source: https://arxiv.org/abs/2608.30571 (Min-Chi Wang, Ruey-Lin Sheu and Huu-Quang Nguyen, Last
two pieces of the puzzle for unsolvability of a system of two quadratic (in)equalities),
Theorems 5, 6 and 9 to 14.

The problem asks, for f(x) = xᵀAx + 2aᵀx + a₀ and g(x) = xᵀBx + 2bᵀx + b₀ on ℝⁿ with A, B
symmetric, for necessary and sufficient conditions, ideally checkable through matrix pencils, for
{f = 0} ∩ {g = 0} = ∅ (nonhomogeneous Calabi theorem) and for {f ≤ 0} ∩ {g = 0} = ∅
(nonhomogeneous strict Finsler lemma).

Earlier work. The theorems and their matrix versions are those of the paper; only this Lean
statement and its proof are claimed here. The parent statement arxiv-2608.30571 (statement by
@dogaozden, merged proof by @muhuuh, pull request 193020) is the auxiliary Lemma 11 of the paper;
the review of the parent (issue 234434, @CydeWeys) notes that the two theorems themselves are not
stated. This edition states them.

What is stated, for all n and all symmetric A, B:
* Theorem 5: {f = 0} ∩ {g = 0} = ∅ holds iff exactly one of (C1), (C2), (C3) holds.
* Theorem 6: if g takes both positive and negative values, then {f ≤ 0} ∩ {g = 0} = ∅ holds iff
  exactly one of (F1), (F2), (F3) holds.
* Theorems 13, 11, 10 and 14, 12, 9: each of the six conditions is equivalent to a condition on
  the matrices, (C1-1), (C2-1), (C3-1), (F1-1), (F2-1), (F3-1).
* Section 7, the computation of the pencils (`PencilRule`): with S a basis matrix of the complement
  of the common null space of the bordered matrices F, G, the boundary of {(l, m) | l F + m G ⪰ 0}
  is the set of its points with det(l SᵀFS + m SᵀGS) = 0, and on the unit circle this determinant
  has finitely many zeros unless the pencil is {(0, 0)}. So the pencil is found by computing the
  roots of one polynomial and testing the roots and one point between any two neighbours. The
  same is stated for {ξ | F + ξ G ⪰ 0}.
* The case that Theorem 6 leaves out, g ≥ 0 everywhere (for g ≤ 0 replace g by -g, which has the
  same zeros): {f ≤ 0} ∩ {g = 0} = ∅ holds iff the matrix test for f passes on the affine subspace
  {g = 0}. This is elementary and is not in the paper; it is added so that the second question is
  answered for every g.
* Formula (44) of the paper, restricted to an affine subspace u + range U: positivity there is
  the matrix test `PosTestOn`. So the tests in (C2-1), (C3-1), (F2-1), (F3-1) give the same
  answer for every choice of the spanning matrices U and V.

Choices made here.
* The paper writes min f = a₀ - aᵀA†a with the Moore-Penrose inverse, when A ⪰ 0 and a ∈ R(A).
  Here `PosTest` asks for a solution w of A w = -a and uses aᵀw + a₀, the value of f at w. The
  vector w = -A†a is such a solution, and the value is the same for all solutions, so this is the
  paper's test without the notation A†.
* In (C3-1) and (F3-1) the matrix V has columns spanning N(cᵀ) (resp. N(bᵀ)); they need not be
  independent. The condition VᵀDV ⪰ 0 is kept as in Theorem 8 of the paper; the parent statement
  (Lemma 11) is the paper's way to rewrite it.
* `Separates` is Definition 1 of the paper and (C3) is its Definition 2.
* The algorithms of the paper evaluate these matrix conditions, with the pencils computed as in
  `PencilRule`. They are not formalized as programs.
* Lemmas 17 and 18 of the paper say that the determinant of `PencilRule` is not a constant
  polynomial. For G = 0 and F positive definite it is a nonzero constant, so `PencilRule` only says
  that it has finitely many zeros. That all its roots are real is not stated.
-/

namespace OMA.S_arxiv_2608_30571_c2

open Matrix

/-- The quadratic function `xᵀAx + 2aᵀx + a₀`. -/
def quad {m : Type} [Fintype m] (A : Matrix m m ℝ) (a : m → ℝ) (a₀ : ℝ) (x : m → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x) + 2 * (a ⬝ᵥ x) + a₀

/-- The bordered matrix `[A a; aᵀ a₀]`, formula (42) of the paper. -/
def bord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (a₀ : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  fromBlocks A (replicateCol Unit a) (replicateRow Unit a) (of fun _ _ => a₀)

/-- Exactly one of three statements holds. -/
def ExactlyOne (p q r : Prop) : Prop :=
  (p ∨ q ∨ r) ∧ ¬ (p ∧ q) ∧ ¬ (p ∧ r) ∧ ¬ (q ∧ r)

section Conditions

variable {n : ℕ} (f g : (Fin n → ℝ) → ℝ)

/-- Definition 1: the surface `{g = 0}` separates the set `S`. -/
def Separates (S : Set (Fin n → ℝ)) : Prop :=
  ∃ L₁ L₂ : Set (Fin n → ℝ), L₁.Nonempty ∧ L₂.Nonempty ∧ L₁ ∪ L₂ = S ∧
    (∀ u ∈ L₁, g u < 0) ∧ ∀ v ∈ L₂, 0 < g v

/-- (C1): some Lagrangian function is positive. -/
def C1 : Prop := ∃ l m : ℝ, (l, m) ≠ (0, 0) ∧ ∀ x, 0 < l * f x + m * g x

/-- (C2): some Lagrangian function, unique up to a positive factor, is nonnegative with minimal
value 0, and the conjugate function has one strict sign on its set of zeros. -/
def C2 : Prop := ∃ l m : ℝ, (l, m) ≠ (0, 0) ∧ (∀ x, 0 ≤ l * f x + m * g x) ∧
  (∃ x, l * f x + m * g x = 0) ∧
  (∀ l' m' : ℝ, (l', m') ≠ (0, 0) → (∀ x, 0 ≤ l' * f x + m' * g x) →
    ∃ t : ℝ, 0 < t ∧ l' = t * l ∧ m' = t * m) ∧
  ((∀ x, l * f x + m * g x = 0 → 0 < m * f x - l * g x) ∨
    ∀ x, l * f x + m * g x = 0 → m * f x - l * g x < 0)

/-- (C3), Definition 2: the separation property. -/
def C3 : Prop := Separates f {x | g x = 0} ∨ Separates g {x | f x = 0}

/-- (F1). -/
def F1 : Prop := ∃ ξ : ℝ, ∀ x, 0 < f x + ξ * g x

/-- (F2). -/
def F2 : Prop := ∃ ξ : ℝ, (∀ x, 0 ≤ f x + ξ * g x) ∧ (∃ x, f x + ξ * g x = 0) ∧
  (∀ ξ' : ℝ, (∀ x, 0 ≤ f x + ξ' * g x) → ξ' = ξ) ∧
  ((∀ x, f x + ξ * g x = 0 → 0 < g x) ∨ ∀ x, f x + ξ * g x = 0 → g x < 0)

/-- (F3): the surface `{g = 0}` separates `{f ≤ 0}`. -/
def F3 : Prop := Separates g {x | f x ≤ 0}

end Conditions

section Tests

/-- The matrix test for `xᵀAx + 2aᵀx + a₀ > 0` for all `x`: `A ⪰ 0`, `a ∈ R(A)`, and the minimal
value, taken at a solution `w` of `A w = -a`, is positive. -/
def PosTest {m : Type} [Fintype m] (A : Matrix m m ℝ) (a : m → ℝ) (a₀ : ℝ) : Prop :=
  A.PosSemidef ∧ ∃ w, A *ᵥ w = -a ∧ 0 < a ⬝ᵥ w + a₀

variable {n : ℕ}

/-- The same test for the restriction of `xᵀCx + 2cᵀx + c₀` to the points `u + U y`. -/
def PosTestOn {k : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (c₀ : ℝ) (u : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  PosTest (Uᵀ * C * U) (Uᵀ *ᵥ (C *ᵥ u + c)) (quad C c c₀ u)

/-- `D` is symmetric with exactly one negative eigenvalue, counted with multiplicity. -/
def OneNeg (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ hD : D.IsHermitian, (Finset.univ.filter fun i => hD.eigenvalues i < 0).card = 1

variable (A B : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) (a₀ b₀ : ℝ)

/-- The matrix pencil `{(l, m) | l F + m G ⪰ 0}`, formula (45). -/
def pencil₂ : Set (ℝ × ℝ) := {p | (p.1 • bord A a a₀ + p.2 • bord B b b₀).PosSemidef}

/-- The matrix pencil `{ξ | F + ξ G ⪰ 0}`, formula (46). -/
def pencil₁ : Set ℝ := {ξ | (bord A a a₀ + ξ • bord B b b₀).PosSemidef}

/-- The columns of `S` are a basis of `(N(F) ∩ N(G))ᗮ`, Section 7.2 of the paper. -/
def Reduces {m : Type} [Fintype m] (F G : Matrix m m ℝ) {k : ℕ} (S : Matrix m (Fin k) ℝ) : Prop :=
  Function.Injective S.mulVec ∧
    Set.range S.mulVec = {z | ∀ y, F *ᵥ y = 0 → G *ᵥ y = 0 → z ⬝ᵥ y = 0}

/-- How the two pencils are computed (Section 7 of the paper): they are closed and convex, a matrix
`S` as above exists, and for each such `S` the boundary of a pencil is cut out by one determinant
that has finitely many zeros (on the unit circle, for `pencil₂`) unless the pencil is trivial. -/
def PencilRule : Prop :=
  (IsClosed (pencil₂ A B a b a₀ b₀) ∧ Convex ℝ (pencil₂ A B a b a₀ b₀)) ∧
  (IsClosed (pencil₁ A B a b a₀ b₀) ∧ Convex ℝ (pencil₁ A B a b a₀ b₀)) ∧
  (∃ (k : ℕ) (S : Matrix (Fin n ⊕ Unit) (Fin k) ℝ), Reduces (bord A a a₀) (bord B b b₀) S) ∧
  ∀ (k : ℕ) (S : Matrix (Fin n ⊕ Unit) (Fin k) ℝ), Reduces (bord A a a₀) (bord B b b₀) S →
    frontier (pencil₂ A B a b a₀ b₀) = {p | p ∈ pencil₂ A B a b a₀ b₀ ∧
      (Sᵀ * (p.1 • bord A a a₀ + p.2 • bord B b b₀) * S).det = 0} ∧
    (pencil₂ A B a b a₀ b₀ ≠ {(0, 0)} → {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1 ∧
      (Sᵀ * (p.1 • bord A a a₀ + p.2 • bord B b b₀) * S).det = 0}.Finite) ∧
    frontier (pencil₁ A B a b a₀ b₀) = {ξ | ξ ∈ pencil₁ A B a b a₀ b₀ ∧
      (Sᵀ * (bord A a a₀ + ξ • bord B b b₀) * S).det = 0} ∧
    ((pencil₁ A B a b a₀ b₀).Nonempty →
      {ξ : ℝ | (Sᵀ * (bord A a a₀ + ξ • bord B b b₀) * S).det = 0}.Finite)

/-- (C1-1). -/
def C11 : Prop := pencil₂ A B a b a₀ b₀ ≠ {(0, 0)} ∧
  ∀ p ∈ intrinsicInterior ℝ (pencil₂ A B a b a₀ b₀),
    PosTest (p.1 • A + p.2 • B) (p.1 • a + p.2 • b) (p.1 * a₀ + p.2 * b₀)

/-- (C2-1). -/
def C21 : Prop := ∃ l m : ℝ, (l, m) ≠ (0, 0) ∧
  pencil₂ A B a b a₀ b₀ = {p | ∃ t : ℝ, 0 ≤ t ∧ p = (t * l, t * m)} ∧
  ∃ u, (l • A + m • B) *ᵥ u = -(l • a + m • b) ∧
    (l • a + m • b) ⬝ᵥ u + (l * a₀ + m * b₀) = 0 ∧
    ∃ (k : ℕ) (U : Matrix (Fin n) (Fin k) ℝ),
      Set.range U.mulVec = {y | (l • A + m • B) *ᵥ y = 0} ∧
      (PosTestOn (m • A - l • B) (m • a - l • b) (m * a₀ - l * b₀) u U ∨
        PosTestOn (l • B - m • A) (l • b - m • a) (l * b₀ - m * a₀) u U)

/-- (C3-1). -/
def C31 : Prop := ∃ σ τ : ℝ, (σ, τ) ≠ (0, 0) ∧ σ • A + τ • B = 0 ∧ σ • a + τ • b ≠ 0 ∧
  OneNeg (τ • A - σ • B) ∧
  ∃ (k : ℕ) (V : Matrix (Fin n) (Fin k) ℝ),
    Set.range V.mulVec = {y | (σ • a + τ • b) ⬝ᵥ y = 0} ∧
    PosTestOn (τ • A - σ • B) (τ • a - σ • b) (τ * a₀ - σ * b₀)
      ((-(σ * a₀ + τ * b₀) / (2 * ((σ • a + τ • b) ⬝ᵥ (σ • a + τ • b)))) • (σ • a + τ • b)) V

/-- (F1-1). -/
def F11 : Prop := (pencil₁ A B a b a₀ b₀).Nonempty ∧
  ∀ ξ ∈ intrinsicInterior ℝ (pencil₁ A B a b a₀ b₀),
    PosTest (A + ξ • B) (a + ξ • b) (a₀ + ξ * b₀)

/-- (F2-1). -/
def F21 : Prop := ∃ ξ : ℝ, pencil₁ A B a b a₀ b₀ = {ξ} ∧
  ∃ u, (A + ξ • B) *ᵥ u = -(a + ξ • b) ∧ (a + ξ • b) ⬝ᵥ u + (a₀ + ξ * b₀) = 0 ∧
    ∃ (k : ℕ) (U : Matrix (Fin n) (Fin k) ℝ),
      Set.range U.mulVec = {y | (A + ξ • B) *ᵥ y = 0} ∧
      (PosTestOn B b b₀ u U ∨ PosTestOn (-B) (-b) (-b₀) u U)

/-- (F3-1). -/
def F31 : Prop := B = 0 ∧ b ≠ 0 ∧ OneNeg A ∧
  ∃ (k : ℕ) (V : Matrix (Fin n) (Fin k) ℝ), Set.range V.mulVec = {y | b ⬝ᵥ y = 0} ∧
    PosTestOn A a a₀ ((-b₀ / (2 * (b ⬝ᵥ b))) • b) V

end Tests

/-- The nonhomogeneous Calabi theorem and the nonhomogeneous strict Finsler lemma, with their
matrix versions. -/
theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) (a₀ b₀ : ℝ),
    A.IsSymm → B.IsSymm →
    -- Theorem 5
    ((¬ ∃ x, quad A a a₀ x = 0 ∧ quad B b b₀ x = 0) ↔
      ExactlyOne (C1 (quad A a a₀) (quad B b b₀)) (C2 (quad A a a₀) (quad B b b₀))
        (C3 (quad A a a₀) (quad B b b₀))) ∧
    -- Theorem 6
    ((∃ x, 0 < quad B b b₀ x) → (∃ x, quad B b b₀ x < 0) →
      ((¬ ∃ x, quad A a a₀ x ≤ 0 ∧ quad B b b₀ x = 0) ↔
        ExactlyOne (F1 (quad A a a₀) (quad B b b₀)) (F2 (quad A a a₀) (quad B b b₀))
          (F3 (quad A a a₀) (quad B b b₀)))) ∧
    -- Theorems 13, 11, 10
    (C1 (quad A a a₀) (quad B b b₀) ↔ C11 A B a b a₀ b₀) ∧
    (C2 (quad A a a₀) (quad B b b₀) ↔ C21 A B a b a₀ b₀) ∧
    (C3 (quad A a a₀) (quad B b b₀) ↔ C31 A B a b a₀ b₀) ∧
    -- Theorems 14, 12, 9
    (F1 (quad A a a₀) (quad B b b₀) ↔ F11 A B a b a₀ b₀) ∧
    (F2 (quad A a a₀) (quad B b b₀) ↔ F21 A B a b a₀ b₀) ∧
    (F3 (quad A a a₀) (quad B b b₀) ↔ F31 A B a b a₀ b₀) ∧
    -- Section 7
    PencilRule A B a b a₀ b₀ ∧
    -- the case g ≥ 0
    ((∀ x, 0 ≤ quad B b b₀ x) →
      ((¬ ∃ x, quad A a a₀ x ≤ 0 ∧ quad B b b₀ x = 0) ↔
        ∀ u, B *ᵥ u = -b → b ⬝ᵥ u + b₀ = 0 →
          ∀ (k : ℕ) (U : Matrix (Fin n) (Fin k) ℝ), Set.range U.mulVec = {y | B *ᵥ y = 0} →
            PosTestOn A a a₀ u U)) ∧
    -- formula (44) on an affine subspace
    (∀ (k : ℕ) (u : Fin n → ℝ) (U : Matrix (Fin n) (Fin k) ℝ),
      PosTestOn A a a₀ u U ↔ ∀ y, 0 < quad A a a₀ (u + U *ᵥ y)) := by
  sorry

end OMA.S_arxiv_2608_30571_c2
