-- corrects: arxiv-2412.17385
import Mathlib

/-!
# Which sets are strictly epicompact

Source: https://arxiv.org/abs/2412.17385 (Kosuke Ishizuka, An application of the spherical completion to
finite-dimensional normed spaces), Section 3. The question is Schikhof's (reference [7] of the paper, Section 7).

The problem text on the site: "Characterise the strictly epicompact sets. The source calls this an open problem; its
setting is finite-dimensional normed spaces over a non-spherically complete (non-archimedean) valued field."

Let K be a field with a non-archimedean absolute value whose set of values is dense, with valuation ring B, and let A be
a B-submodule of a finite-dimensional vector space E over K. By Definition 3.1 of the paper A is strictly epicompact if
every linear image T(A) in a finite-dimensional space is the intersection of its multiples λ T(A), |λ| > 1
(`StrictlyEpicompact`; for A itself this property is called `Edged` here).

The answer given here is a finite test, in every dimension. Take any basis x_1, ..., x_n of the span of A, and let
d_i be the distance of x_i to the span of x_1, ..., x_(i-1), measured by A (`gaugeDist`: the infimum of |c| such that x_i lies
in c A up to an element of that span). Let r be the number of the i for which d_i is a value |c|, c ≠ 0, of the field
(`count`). Vectors e_1, ..., e_r are orthonormal for A if ∑ c_j e_j lies in A exactly when all |c_j| ≤ 1.

What is stated here (`main`):
* (The criterion.) A is strictly epicompact if and only if it is edged and has r orthonormal vectors.
* (The same, as a test of the basis.) A is strictly epicompact if and only if it is edged and every d_i that is a value
  |c|, c ≠ 0, is attained: x_i lies in c A up to an element of the span of x_1, ..., x_(i-1).
* (The number r.) It does not depend on the basis, and A never has more than r orthonormal vectors.
* (Products.) A × B is strictly epicompact if and only if A and B are.
* (When the condition is automatic.) If K is spherically complete, then every edged A is strictly epicompact. If K is
  complete but not spherically complete, then there is a bounded edged A in K² that spans K² and is not strictly epicompact.

The paper's case is included: K complete, A bounded; A need not span E. The first two points are a criterion that does
not depend on the basis chosen, not a classification up to isomorphism.

The paper turns the question by duality into a condition (SE) on a normed space, that functionals of norm 1 on subspaces
have extensions of norm 1 (Proposition 3.3, after Schikhof), reduces (SE) to all quotients or all subspaces of smaller
dimension (Corollary 3.7 and Lemma 3.8), and settles it from a classification of the normed spaces of dimension 3 and 4,
and for those whose norms are all values of the field (Corollary 3.5). The criterion above needs one basis only and
holds in every dimension; it is not in the paper. For dimension 2 it agrees with Theorem 3.6 of the paper. On products
the paper proves the case of a one-dimensional factor (Theorem 4.22, for (SE)) and says that "it is not known that a
direct sum of normed spaces satisfying (SE) also satisfies (SE)"; the point on products is the general case, for sets.

The parent statement arxiv-2412.17385 (proof by @DanielZagaynov, pull request 207540) is Proposition 2.4 of the paper, a
lemma on distances in valued fields; the site's review notes that it gives no characterization of strictly epicompact
sets.

On the hypotheses: the paper has K complete and A bounded for a norm on E; neither is needed for the criterion.
Only the last point assumes K complete, and it needs this: K can be incomplete with a spherically complete completion.
For a discrete valuation the definition is not meaningful in this form, since then only A = 0 is edged among bounded
sets.
-/

namespace OMA.S_arxiv_2412_17385_c2

open scoped Pointwise

section
variable {K : Type} [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E]

/-- `A` is a submodule over the valuation ring. -/
def IsBallModule (K : Type) [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E] (A : Set E) : Prop :=
  0 ∈ A ∧ (∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) ∧ ∀ c : K, ‖c‖ ≤ 1 → ∀ x ∈ A, c • x ∈ A

/-- `A` is the intersection of the sets `λ A` with `|λ| > 1`. -/
def Edged (K : Type) [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E] (A : Set E) : Prop :=
  A = ⋂ (l : K) (_ : 1 < ‖l‖), l • A

/-- All linear images of `A` in finite-dimensional spaces are edged. -/
def StrictlyEpicompact (K : Type) [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E] (A : Set E) : Prop :=
  ∀ (F : Type) [AddCommGroup F] [Module K F] [FiniteDimensional K F] (T : E →ₗ[K] F), Edged K (T '' A)

/-- The distance of `x` to the subspace `D`, measured by `A`. -/
noncomputable def gaugeDist (A : Set E) (D : Submodule K E) (x : E) : ℝ :=
  sInf {t | ∃ c : K, ‖c‖ = t ∧ ∃ a ∈ A, ∃ d ∈ D, x = c • a + d}

/-- The span of the vectors of the basis before the `i`-th one. -/
def earlier (A : Set E) {n : ℕ} (b : Module.Basis (Fin n) K (Submodule.span K A)) (i : Fin n) : Submodule K E :=
  Submodule.span K {x | ∃ j < i, x = b j}

/-- The number of the vectors of a basis whose distance to the span of the earlier ones is a value of the field. -/
noncomputable def count (A : Set E) {n : ℕ} (b : Module.Basis (Fin n) K (Submodule.span K A)) : ℕ :=
  Nat.card {i : Fin n // ∃ c : K, c ≠ 0 ∧ gaugeDist A (earlier A b i) (b i) = ‖c‖}

/-- The vectors are orthonormal for `A`. -/
def OrthonormalFor (K : Type) [DenselyNormedField K] {E : Type} [AddCommGroup E] [Module K E] (A : Set E) {r : ℕ}
    (e : Fin r → E) : Prop :=
  ∀ c : Fin r → K, ∑ j, c j • e j ∈ A ↔ ∀ j, ‖c j‖ ≤ 1

/-- Every decreasing sequence of closed balls has a common point. -/
def SphericallyComplete (K : Type) [DenselyNormedField K] : Prop :=
  ∀ (z : ℕ → K) (r : ℕ → ℝ), (∀ n, 0 ≤ r n) → Antitone r →
    (∀ n, Metric.closedBall (z (n + 1)) (r (n + 1)) ⊆ Metric.closedBall (z n) (r n)) →
    (⋂ n, Metric.closedBall (z n) (r n)).Nonempty
end

theorem main :
  ∀ (K : Type) [DenselyNormedField K] [IsUltrametricDist K],
    (∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] (A : Set E), IsBallModule K A →
      -- the criterion, for any basis of the span of `A`
      (∀ (n : ℕ) (b : Module.Basis (Fin n) K (Submodule.span K A)),
        (StrictlyEpicompact K A ↔ Edged K A ∧ ∃ e : Fin (count A b) → E, OrthonormalFor K A e) ∧
        -- the same, by looking at the distances of this basis only
        (StrictlyEpicompact K A ↔ Edged K A ∧ ∀ (i : Fin n) (c : K), c ≠ 0 → gaugeDist A (earlier A b i) (b i) = ‖c‖ →
          ∃ a ∈ A, ∃ d ∈ earlier A b i, (b i : E) = c • a + d) ∧
        ∀ (r : ℕ) (e : Fin r → E), OrthonormalFor K A e → r ≤ count A b) ∧
      -- the number does not depend on the basis
      (∀ (n m : ℕ) (b : Module.Basis (Fin n) K (Submodule.span K A)) (b' : Module.Basis (Fin m) K (Submodule.span K A)),
        count A b = count A b') ∧
      -- spherically complete fields
      (SphericallyComplete K → Edged K A → StrictlyEpicompact K A)) ∧
    -- products
    (∀ (E F : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] [AddCommGroup F] [Module K F]
      [FiniteDimensional K F] (A : Set E) (B : Set F), IsBallModule K A → IsBallModule K B →
      (StrictlyEpicompact K (A ×ˢ B) ↔ StrictlyEpicompact K A ∧ StrictlyEpicompact K B)) ∧
    -- complete fields that are not spherically complete
    (CompleteSpace K → ¬ SphericallyComplete K → ∃ A : Set (K × K), IsBallModule K A ∧ Bornology.IsBounded A ∧
      Submodule.span K A = ⊤ ∧ Edged K A ∧ ¬ StrictlyEpicompact K A) := by
  sorry

end OMA.S_arxiv_2412_17385_c2
