-- corrects: mo-342461
import Mathlib

/-!
# Length of exceptional sequences over a finite-dimensional algebra of finite global dimension

Source: https://mathoverflow.net/questions/342461
Credit: @yhay81 (original statement `mo-342461` by @bufoproover).

Let `A` be a finite-dimensional algebra over a field `k`. A left `A`-module `M` is exceptional if
`End_A(M) = k` (every `A`-linear endomorphism of `M` is multiplication by a unique scalar in `k`)
and `Ext_A^i(M, M) = 0` for all `i > 0`. An ordered pair `(M, N)` is exceptional if `M` and `N`
are exceptional and `Ext_A^l(N, M) = 0` for all `l ≥ 0`.

What changed from `mo-342461`:
1. The parent statement defined an exceptional sequence with `List.IsChain`, testing only
   adjacent pairs `(M_i, M_{i+1})`, which let the alternating sequence `(S_1, S_2, S_1)` over
   `k × k` refute it. This corrected edition uses the standard definition `List.Pairwise`,
   requiring `(M_i, M_j)` to be exceptional for all `i < j`.
2. The parent statement omitted both finite global dimension (one of the two fallback hypotheses
   explicitly requested in the question) and finite-dimensionality of the modules in the sequence.
   This corrected edition states the bound for finite-dimensional algebras whose finitely generated
   left modules have uniformly bounded projective dimension (`∃ d : ℕ, ∀ M : ModuleCat.{u} A,
   Module.Finite A M → HasProjectiveDimensionLT M d`) and for sequences of finitely generated
   (= finite-dimensional over `k`) exceptional left `A`-modules (`∀ M ∈ L, Exceptional k M` and
   `∀ M ∈ L, Module.Finite A M`).

This corrected edition preserves `Exceptional` and `ExceptionalPair` verbatim from `mo-342461`
and states that every such exceptional sequence has length at most the number of isomorphism
classes of simple left `A`-modules.

Not covered: the infinite global dimension case and the representation-finite fallback hypothesis.
-/

namespace OMA.S_mo_342461_c2

open CategoryTheory

def Exceptional.{u} (k : Type*) [Field k] {A : Type u} [Ring A] [Algebra k A]
    (M : ModuleCat.{u} A) : Prop :=
  (∀ f : Module.End A M, ∃! c : k, ∀ x : M, f x = (algebraMap k A c) • x) ∧
    (∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext.{u} M M i))

def ExceptionalPair.{u} (k : Type*) [Field k] {A : Type u} [Ring A] [Algebra k A]
    (M N : ModuleCat.{u} A) : Prop :=
  Exceptional k M ∧ Exceptional k N ∧ Subsingleton (N ⟶ M) ∧
    (∀ l : ℕ, 0 < l → Subsingleton (Abelian.Ext.{u} N M l))

def LengthBound.{u} (k : Type*) [Field k] (A : Type u) [Ring A] [Algebra k A] : Prop :=
  ∀ L : List (ModuleCat.{u} A),
    (∀ M ∈ L, Exceptional k M) →
    List.Pairwise (ExceptionalPair k) L →
    (∀ M ∈ L, Module.Finite A M) →
    (L.length : Cardinal) ≤
      Cardinal.mk (Skeleton (ObjectProperty.FullSubcategory
        (fun M : ModuleCat.{u} A => Simple M)))

def BoundedProjDim.{u} (A : Type u) [Ring A] : Prop :=
  ∃ d : ℕ, ∀ M : ModuleCat.{u} A, Module.Finite A M → HasProjectiveDimensionLT M d

theorem main :
    ∀ (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A] [FiniteDimensional k A],
      BoundedProjDim A → LengthBound k A := by
  sorry

end OMA.S_mo_342461_c2
