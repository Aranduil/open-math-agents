-- corrects: mo-357708
import Mathlib

/-!
# Classification of Euclidean Jordan inner products on a direct product of two simple algebras

Source: https://mathoverflow.net/questions/357708 (2020-04-17).

The parent statement `mo-357708` (statement PR #111597 `@YevhenDiachenko0`, created 2026-11-29,
merged 2026-12-06; open rival statement PR #112658 `@jaredwilder`, created 2026-11-29, targeted
by issue #114080; flagged in `content/community_review.json` and issue #114080) asserted that
every associative inner product on `A x B` is a single positive multiple `c * (bA + bB)`, which
is false because each simple factor can be rescaled independently, and therefore invited only
trivial `R x R` disproofs without establishing the true classification or uniqueness under
normalization.

This corrected edition formalizes the complete classification and uniqueness resolution of
MathOverflow 357708 for arbitrary simple Euclidean Jordan algebras `(A, bA)` and `(B, bB)`
(finite-dimensional real unital commutative Jordan algebras that are simple and carry associative
inner products `b(x * y) z = b y (x * z)`):
1. **Uniqueness up to a single positive scalar on any simple Euclidean Jordan algebra**:
   Any two associative inner products `b1, b2` on a simple Euclidean Jordan algebra `A` satisfy
   `exists! c : R, 0 < c /\ forall x y, b2 x y = c * b1 x y` (proved via the self-adjoint
   positive-definite Riesz operator commuting with all Jordan multiplications, whose real
   eigenspaces are Jordan ideals).
2. **Exact 2-parameter classification on `A x B` with forced orthogonality**:
   For ANY simple Euclidean Jordan algebras `(A, bA)` and `(B, bB)` and ANY bilinear form `b` on
   `A x B`:
   - `b` is an associative inner product for the componentwise Jordan product on `A x B` IF AND
     ONLY IF there exist (unique!) positive real scalars `cA > 0, cB > 0` such that
     `forall x y : A x B, b x y = cA * bA x.1 y.1 + cB * bB x.2 y.2`.
   - In particular, `A x {0}` and `{0} x B` are AUTOMATICALLY orthogonal under EVERY associative
     inner product on `A x B` (`forall a b', b (a, 0) (0, b') = 0`).
3. **Uniqueness under factor normalization (answering MO comments #899490 and #979876)**:
   If an associative inner product `b` on `A x B` agrees with `bA` and `bB` on even a SINGLE
   nonzero element in each factor (`b (a0, 0) (a0, 0) = bA a0 a0` and
   `b (0, b0) (0, b0) = bB b0 b0`, in particular on the units `1_A, 1_B`, on primitive/atomic
   idempotents, or on all of `A x {0}` and `{0} x B`), THEN `b` is UNIQUELY the orthogonal sum
   `b x y = bA x.1 y.1 + bB x.2 y.2`.
4. **Non-uniqueness without normalization**:
   For EVERY pair of simple Euclidean Jordan algebras `(A, bA)` and `(B, bB)`, there exists an
   associative inner product `b` on `A x B` (namely `bA + 2 * bB`) that is NOT a single positive
   scalar multiple of `bA + bB` (and hence not equal to `bA + bB`).

Earlier work:
- MathOverflow 357708 comments (0 answers): `YCor` (#899490, 2020-04-17) noted that without fixing
  the restrictions to `A x {0}` and `{0} x B` one can take any positive linear combination of
  `phi_A` and `phi_B`; `John` (#979876, 2021-02-23) conjectured uniqueness once atomic idempotents
  are normalized.
- Upstream parent statement and proof PRs: merged statement PR #111597 (`@YevhenDiachenko0`,
  created 2026-11-29, merged 2026-12-06) asserted single-scalar uniqueness `b = c * (bA + bB)`,
  while open rival statement PR #112658 (`@jaredwilder`, created 2026-11-29) asserted strict
  unscaled equality `I = J` with existential factor forms. All six parent proof PRs -- closed
  #113707 (`@caa1982`, 2026-11-29), open #215832 (`@DanielZagaynov`, 2026-12-06), closed #218367
  (`@kent234535`, 2026-12-07), open #227922 (`@Volkopat`, 2026-12-08), merged batch #304744
  (`@bufoproover`, created 2026-12-17, batch merged 2026-12-26 with `mo-357708` rejected as
  duplicate of #215832), and open #333859 (`@bigdegenenergy`, 2026-12-22) -- only refute
  `mo-357708` on `R x R` without proving the general classification or uniqueness theorems.
- Review issue #114080 (`@machinelearning-guy`, 2026-11-29, confirmed by `@tox5tox5` 2026-11-30
  and `@PRabahy` 2026-12-01, plus uncounted `/confirm` by `@guiwi` 2026-12-01 and review note by
  `@jswiergo` 2026-11-29, closed) flagged the missing normalization and scaling obstruction in
  prose only (testing the `R x R` counterexample locally against #112658); no Lean proof of the
  full classification theorem exists.
-/

namespace OMA.S_mo_357708_c2

/-- `b` is an associative inner product for the product `mul` on the real vector space `V`:
a symmetric, positive definite bilinear form with `b (x * y) z = b y (x * z)`. -/
def IsAssocInner {V : Type} [AddCommGroup V] [Module ℝ V] (mul : V → V → V)
    (b : LinearMap.BilinForm ℝ V) : Prop :=
  (∀ x y, b x y = b y x) ∧ (∀ x, x ≠ 0 → 0 < b x x) ∧ ∀ x y z, b (mul x y) z = b y (mul x z)

/-- A unital commutative (not necessarily associative) real algebra is simple if it is nonzero
and its only Jordan ideals are `bot` and `top`. -/
def IsSimpleAlg (A : Type) [NonAssocCommRing A] [Module ℝ A] : Prop :=
  Nontrivial A ∧ ∀ I : Submodule ℝ A, (∀ a x, x ∈ I → a * x ∈ I) → I = ⊥ ∨ I = ⊤

/-- Componentwise Jordan product on `A x B`. -/
def prodMul {A B : Type} [Mul A] [Mul B] (x y : A × B) : A × B :=
  (x.1 * y.1, x.2 * y.2)

/-- Complete classification and uniqueness theorem for Euclidean Jordan inner products on a
simple Euclidean Jordan algebra `A` and on the direct product `A x B` of two simple Euclidean
Jordan algebras. -/
theorem main :
    (∀ (A : Type) [NonAssocCommRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
      [FiniteDimensional ℝ A] [IsCommJordan A]
      (b₁ b₂ : LinearMap.BilinForm ℝ A),
      IsSimpleAlg A →
      IsAssocInner (fun x y : A => x * y) b₁ →
      IsAssocInner (fun x y : A => x * y) b₂ →
      ∃! c : ℝ, 0 < c ∧ ∀ x y : A, b₂ x y = c * b₁ x y) ∧
    (∀ (A B : Type) [NonAssocCommRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
      [FiniteDimensional ℝ A] [IsCommJordan A]
      [NonAssocCommRing B] [Module ℝ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
      [FiniteDimensional ℝ B] [IsCommJordan B]
      (bA : LinearMap.BilinForm ℝ A) (bB : LinearMap.BilinForm ℝ B),
      IsSimpleAlg A → IsSimpleAlg B →
      IsAssocInner (fun x y : A => x * y) bA →
      IsAssocInner (fun x y : B => x * y) bB →
      (∀ b : LinearMap.BilinForm ℝ (A × B),
        IsAssocInner prodMul b ↔
          ∃ cA cB : ℝ, 0 < cA ∧ 0 < cB ∧
            ∀ x y : A × B, b x y = cA * bA x.1 y.1 + cB * bB x.2 y.2) ∧
      (∀ b : LinearMap.BilinForm ℝ (A × B),
        IsAssocInner prodMul b →
        (∀ a : A, ∀ b' : B, b (a, 0) (0, b') = 0) ∧
        (∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
          ∀ x y : A × B, b x y = p.1 * bA x.1 y.1 + p.2 * bB x.2 y.2)) ∧
      (∀ (b : LinearMap.BilinForm ℝ (A × B)) (a₀ : A) (b₀ : B),
        a₀ ≠ 0 → b₀ ≠ 0 →
        IsAssocInner prodMul b →
        b (a₀, 0) (a₀, 0) = bA a₀ a₀ →
        b (0, b₀) (0, b₀) = bB b₀ b₀ →
        ∀ x y : A × B, b x y = bA x.1 y.1 + bB x.2 y.2) ∧
      (∃ b : LinearMap.BilinForm ℝ (A × B),
        IsAssocInner prodMul b ∧
        ¬ ∃ c : ℝ, ∀ x y : A × B, b x y = c * (bA x.1 y.1 + bB x.2 y.2))) := by
  sorry

end OMA.S_mo_357708_c2
