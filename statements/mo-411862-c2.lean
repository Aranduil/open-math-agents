-- corrects: mo-411862
import Mathlib

/-!
# Dimension of translation-invariant ordered noncommutative polynomials modulo shuffles

This is a corrected edition of `mo-411862`.

Source: https://mathoverflow.net/questions/411862
Parent formalization: `statements/mo-411862.lean` (AI-generated with Codex, model
gpt-6.1-terra, submitted by @Genbox).
Thread status: question by Daniil Rudenko (0 answers, 4 comments).

The MathOverflow question defines `V_r(n)` as the vector space spanned by ordered
noncommutative monomials `x_1^{n_1} ... x_r^{n_r}` of total degree `n`, and `Inv_r(n)`
as the subspace of `P` in `V_r(n)` such that `P(x_1 + t, ..., x_r + t) - P(x_1, ..., x_r)`
vanishes modulo the shuffle product, and asks for a proof of
`dim Inv_r(n) = sum_{i=0}^n C(r - 1, i)` (as well as a nice basis).

The parent statement `mo-411862` only states the ring identity expanding the worked
example `x_1 x_2 + x_2 x_3 - x_1 x_3` under translation by `t`. This corrected edition
states:
1. For any field `K` of characteristic zero, `r >= 1`, and `n >= 2`, the dimension of
   `Inv_r(n)` equals `sum_{i=0}^n C(r - 1, i)`.
2. For any field `K` of characteristic zero and any `r`, `dim Inv_r(0) = 1`.
3. For any field `K` of characteristic zero and `r >= 1`, `dim Inv_r(1) = r - 1`
   (the degree-1 case differs from `sum_{i=0}^1 C(r - 1, i) = r` because there are no
   proper shuffles of degree 1).
4. The parent ring identity for `x_1 x_2 + x_2 x_3 - x_1 x_3` verbatim.

Here the free associative algebra on `x_0, ..., x_{r-1}` (resp. `x_0, ..., x_{r-1}, t`
with `t = Fin.last r`) is represented by `List (Fin r) ->₀ K` (resp.
`List (Fin (r + 1)) ->₀ K`), and modulo the shuffle product means modulo the linear
span of all proper shuffle products `u ш v` with nonempty words `u, v`. Because the
shuffle product is associative and commutative, this span is the augmentation-squared
ideal of the shuffle algebra.

Not covered: an explicit distinguished basis statement in the theorem signature (though
the proof constructs an explicit basis indexed by odd strictly increasing tuples), and
the informal conceptual or matroid interpretation asked for in the post and comments.

Credit: @yhay81
-/

namespace OMA.S_mo_411862_c2

/-- The list of all interleavings (with multiplicity) of two words. -/
def shuffleList {α : Type*} : List α → List α → List (List α)
  | [], v => [v]
  | u, [] => [u]
  | a :: u, b :: v =>
    (shuffleList u (b :: v)).map (a :: ·) ++ (shuffleList (a :: u) v).map (b :: ·)

/-- The shuffle product of two basis words as a noncommutative polynomial over `K`. -/
noncomputable def shufflePoly (K : Type*) [Semiring K] {α : Type*} [DecidableEq α]
    (u v : List α) : List α →₀ K :=
  ((shuffleList u v).map fun w => Finsupp.single w (1 : K)).sum

/-- Substitute `x_i ↦ x_i + t` (where `t = Fin.last r`) into a single basis word. -/
noncomputable def shiftWord (K : Type*) [Semiring K] {r : ℕ} :
    List (Fin r) → (List (Fin (r + 1)) →₀ K)
  | [] => Finsupp.single [] 1
  | a :: u =>
    (shiftWord K u).mapDomain (a.castSucc :: ·) +
      (shiftWord K u).mapDomain (Fin.last r :: ·)

/-- Linear map sending `P(x_0, ..., x_{r-1})` to `P(x_0 + t, ..., x_{r-1} + t) - P(x)`. -/
noncomputable def shiftDiff (K : Type*) [Ring K] (r : ℕ) :
    (List (Fin r) →₀ K) →ₗ[K] (List (Fin (r + 1)) →₀ K) :=
  Finsupp.linearCombination K fun w =>
    shiftWord K w - Finsupp.single (w.map Fin.castSucc) 1

/-- The subspace `V_r(n)` spanned by weakly increasing words of length `n` in `Fin r`. -/
noncomputable def orderedSubspace (K : Type*) [Semiring K] (r n : ℕ) :
    Submodule K (List (Fin r) →₀ K) :=
  Submodule.span K
    {p | ∃ w : List (Fin r), w.length = n ∧ w.Pairwise (· ≤ ·) ∧ p = Finsupp.single w 1}

/-- The subspace spanned by all proper shuffle products `u ш v` (`u ≠ []`, `v ≠ []`). -/
noncomputable def properShuffleSubspace (K : Type*) [Semiring K] (r : ℕ) :
    Submodule K (List (Fin (r + 1)) →₀ K) :=
  Submodule.span K
    {p | ∃ u v : List (Fin (r + 1)), u ≠ [] ∧ v ≠ [] ∧ p = shufflePoly K u v}

/-- The translation-invariant subspace `Inv_r(n)` inside `V_r(n)`. -/
noncomputable def invSubspace (K : Type*) [Ring K] (r n : ℕ) :
    Submodule K (List (Fin r) →₀ K) :=
  orderedSubspace K r n ⊓ (properShuffleSubspace K r).comap (shiftDiff K r)

theorem main :
    (∀ (K : Type) [Field K] [CharZero K] (r n : ℕ), 1 ≤ r → 2 ≤ n →
      Module.finrank K (invSubspace K r n) =
        ∑ i ∈ Finset.range (n + 1), (r - 1).choose i) ∧
    (∀ (K : Type) [Field K] [CharZero K] (r : ℕ),
      Module.finrank K (invSubspace K r 0) = 1) ∧
    (∀ (K : Type) [Field K] [CharZero K] (r : ℕ), 1 ≤ r →
      Module.finrank K (invSubspace K r 1) = r - 1) ∧
    (∀ (R : Type) [Ring R] (x₁ x₂ x₃ t : R),
      (x₁ + t) * (x₂ + t) + (x₂ + t) * (x₃ + t) - (x₁ + t) * (x₃ + t) -
        (x₁ * x₂ + x₂ * x₃ - x₁ * x₃) = t * x₂ + x₂ * t + t ^ 2) := by sorry

end OMA.S_mo_411862_c2
