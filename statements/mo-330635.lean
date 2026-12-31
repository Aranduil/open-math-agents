import Mathlib

/-!
# Ccc forcings and measurable cardinals

Source: https://mathoverflow.net/questions/330635
Credit: @sebastianbachmaier

The whole post (MathOverflow 330635, read through the public API on 1 December 2026, when it had
no answer) reads:
  Suppose $\kappa$ is measurable with a witnessing normal ultrafilter $U$ and $P$ is a ccc
  forcing. Let $\langle p_i: i < \kappa \rangle$ be a sequence of conditions in $P$ such that for
  every $X \in U$, $\{p_i: i \in X\}$ is predense in $P$. Must there exist an infinite
  $X \subseteq \kappa$ such that for every infinite $Y \subseteq X$, $\{p_i: i \in Y \}$ is
  predense in $P$? $D$ is predense in $P$ means: Every condition in $P$ is compatible with some
  condition in $D$.

What is stated: the affirmative answer, for every such κ, U, P and sequence.

Reading choices:
* The cardinal κ is used as the set of ordinals below it: the index type is `κ.ord.ToType`,
  Mathlib's linearly ordered type of order type `κ.ord` (the least ordinal of cardinality κ).
* κ is measurable with a witnessing normal ultrafilter U: κ is uncountable and U is an
  ultrafilter on κ that is non-principal (contains no singleton), κ-complete (the intersection
  of fewer than κ members of U is in U) and normal (every function from κ to κ that is
  regressive on a set in U, f(i) < i, is constant on a set in U). These are the usual
  definitions; `IsNormalMeasure` spells out the three properties of U.
* A forcing is a preordered set, with no greatest element or separativity required (the
  statement for partial orders, or for forcings with a greatest element, is equivalent: pass to
  the quotient partial order, or add a greatest element). Two conditions are compatible when they
  have a common extension, that is, a common lower bound. ccc: every antichain (set of pairwise
  incompatible conditions) is countable.
* Predense is exactly as defined in the post.
* The sequence is any map from κ to P (repetitions allowed); `p '' X` is {p_i : i ∈ X}.
* The existence of a measurable cardinal cannot be proved, so the statement is an implication
  that is of interest in universes that contain one; it is stated for every universe.

Open as far as I know; the post has no answer (comments on the page report special cases).
-/

namespace OMA.S_mo_330635

/-- Two conditions are compatible: they have a common extension (a common lower bound). -/
def Compat {P : Type*} [Preorder P] (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

/-- The countable chain condition: every set of pairwise incompatible conditions is countable. -/
def CCC (P : Type*) [Preorder P] : Prop :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compat p q) → A.Countable

/-- `D` is predense in `P`: every condition in `P` is compatible with some condition in `D`. -/
def Predense {P : Type*} [Preorder P] (D : Set P) : Prop :=
  ∀ q : P, ∃ p ∈ D, Compat q p

/-- `U` is a normal measure on `κ`: an ultrafilter on the ordinals below `κ` that is
non-principal, `κ`-complete and normal. -/
def IsNormalMeasure (κ : Cardinal) (U : Ultrafilter κ.ord.ToType) : Prop :=
  (∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ U) ∧
  (∀ S : Set (Set κ.ord.ToType), Cardinal.mk S < κ → (∀ s ∈ S, s ∈ U) → ⋂₀ S ∈ U) ∧
  (∀ f : κ.ord.ToType → κ.ord.ToType, {i | f i < i} ∈ U → ∃ c, {i | f i = c} ∈ U)

/-- If `κ` is measurable with normal ultrafilter `U`, `P` is a ccc forcing and `p_i` (`i < κ`) are
conditions such that `{p_i : i ∈ X}` is predense for every `X ∈ U`, then there is an infinite
`X ⊆ κ` such that `{p_i : i ∈ Y}` is predense for every infinite `Y ⊆ X`. -/
theorem main :
    ∀ (κ : Cardinal) (U : Ultrafilter κ.ord.ToType) (P : Type*) [Preorder P]
      (p : κ.ord.ToType → P),
      Cardinal.aleph0 < κ → IsNormalMeasure κ U → CCC P →
      (∀ X : Set κ.ord.ToType, X ∈ U → Predense (p '' X)) →
      ∃ X : Set κ.ord.ToType, X.Infinite ∧
        ∀ Y : Set κ.ord.ToType, Y ⊆ X → Y.Infinite → Predense (p '' Y) := by
  sorry

end OMA.S_mo_330635
