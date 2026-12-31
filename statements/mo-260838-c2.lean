-- corrects: mo-260838
import Mathlib

/-!
# Reflective hulls and characterization of reflective subcategories of `Set^M`

Source: https://mathoverflow.net/questions/260838.

The parent statement `mo-260838` (`statements/mo-260838.lean` blob `379188f7c3d9` and proof
`proofs/mo-260838.lean` blob `5c51496053`, added and merged in batch PR #170819 `@AndrewG179`,
2026-12-01, holding 45 pts on the live API; shorter-proof edit in merged PR #213670
`@adamwoodland-personal`, 2026-12-06 to 2026-12-07, live `main` blob `6f7309f6f9fc`; flagged in
`content/community_review.json` and review issue #188019) directly assumed the existence of a
`C`-equivalence `X -> Y` with `Y` in `Hull C` for every `X`, which is literally `Reflects (Hull C)`
itself, instead of establishing conditions on `C` or `D` that guarantee existence of a reflector
or constructing reflective subcategories of `Set^M` distinct from `Set^M`.

This corrected edition reuses the parent `Action (Type u) M` definitions (`MS`, `Orth`, `Eqv`,
`Hull`, `Reflects`, `Repl`) without presupposing reflectivity, and formalizes four results in the
presheaf topos `MS M = Action (Type u) M` for any monoid `M : Type u`:
1. **Unconditional Reflective Hull for Small Families**:
   For every small indexed family `C : I -> MS M` (`I : Type u`), with no reflectivity hypothesis,
   `Hull (Set.range C)` contains every `C i`, is replete, **is reflective** (`Reflects (Hull (Set.range C))`),
   and is the smallest replete reflective full subcategory of `MS M` containing `Set.range C`.
2. **Complete Characterization of Replete Reflective Subcategories (Freyd Criterion)**:
   A replete full subcategory `D : MS M -> Prop` is reflective (`Reflects D`) **if and only if**
   `D` is closed under small products (`ClosedUnderProducts D`), closed under equalizers
   (`ClosedUnderEqualizers D`), and satisfies Freyd's solution-set condition (`SolutionSet D`).
3. **General Hull Closure and Exact Reflectivity Criterion for Arbitrary Classes `C`**:
   For every (possibly large) class `C : MS M -> Prop`, `Hull C` always contains `C`, is replete,
   and is closed under small products and equalizers; moreover, `Reflects (Hull C)` holds
   **if and only if** `SolutionSet (Hull C)`, in which case `Hull C` is the smallest replete
   reflective full subcategory containing `C`.
4. **Proper Nontrivial Reflective Subcategories vs Exhaustive Cogenerator Hull**:
   - The reflective hull of the single trivial two-element `M`-set `Action.trivial M (ULift Bool)`
     is reflective and equals precisely the full subcategory of trivial `M`-sets
     (`forall m x, T.rho m x = x`, itself equivalent to `Type u`). Whenever `M` is nontrivial
     (`exists m : M, m != 1`), this reflective hull is strictly smaller than `MS M` (failing on the
     left regular `M`-set).
   - Conversely, the reflective hull of the single presheaf cogenerator `cogenMS M` (carrier
     `M -> ULift Bool` with right-translation left `M`-action) is all of `MS M`.

Earlier work:
- MathOverflow 260838 (existence reflexive subcategory of topos, asked by Wilson Forero on
  2017-01-29, 0 answers, 2 comments by Todd Trimble on 2017-01-29): Todd Trimble observed that
  `Set^M` is trivially reflective in itself, reformulated the question as the existence of the
  reflective hull of a class `K` in `Set^M` (or a Grothendieck topos), noted that under the weak
  Vopenka principle the limit closure is reflective (citing J. Adamek and J. Rosicky, Locally
  Presentable and Accessible Categories, LMS Lecture Note Series 189, Cambridge Univ. Press, 1994,
  Section 6.D), and referenced M. Barr, J. F. Kennison, and R. Raphael, On reflective and
  coreflective hulls (`math.mcgill.ca/barr/papers/biref.pdf`).
- Classical category theory literature (published results formalized here):
  - Part 1 (existence of the reflective hull of a small set of objects in a complete well-powered
    locally small category via products and subobject intersections / limit closure) is classical
    (J. F. Kennison, 1965; P. J. Freyd and G. M. Kelly, Categories of continuous functors I,
    J. Pure Appl. Algebra 2, 1972, 169-191; J. Adamek, H. Herrlich, and G. E. Strecker, Abstract
    and Concrete Categories: The Joy of Cats, 1990).
  - Parts 2 and 3 (characterization of reflective full subcategories by small products, equalizers,
    and the solution-set condition, and closure of orthogonal hulls under small limits) are direct
    applications of P. J. Freyd's General Adjoint Functor Theorem (Abelian Categories, 1964).
  - Part 4 (trivial `M`-sets as a reflective subcategory equivalent to `Set`, and `M -> Bool` as a
    cogenerator of `Set^M`) is standard in presheaf topos theory (S. Mac Lane and I. Moerdijk,
    Sheaves in Geometry and Logic, 1992).
  This edition claims only this Lean 4 formulation and proof.
- Upstream parent `mo-260838`: merged batch PR #170819 (`@AndrewG179`, created 2026-12-01, merged
  2026-12-01, head `8547f0eda7`, merge `cfc013403c`, adding `statements/mo-260838.lean` blob
  `379188f7c3d9` and `proofs/mo-260838.lean` blob `5c51496053`, holding 45 pts on the live API);
  shorter-proof edit modifying `proofs/mo-260838.lean` in merged PR #213670
  (`@adamwoodland-personal`, created 2026-12-06, merged 2026-12-07, head `57b7116506`, merge
  `2108ebccce`, live `main` blob `6f7309f6f9fc`).
- Review issue #188019 (opened by `@CydeWeys`, 2026-12-03; confirmed by `@jswiergo`, 2026-12-03,
  and `@Cameron-Lyons`, 2026-12-19, with an independent prose check by `@sassmama27`, 2026-12-04;
  closed 2026-12-24 and recorded in `content/community_review.json`; prose review discussion only,
  no Lean proof of a corrected statement was posted).
-/

namespace OMA.S_mo_260838_c2

open CategoryTheory

universe u

/-- The presheaf topos `Set^M` of left `M`-sets in universe `u`. -/
abbrev MS (M : Type u) [Monoid M] := Action (Type u) M

/-- Object `T` is orthogonal to `f : X -> Y` if precomposition with `f` is bijective on
`Hom(-, T)`. -/
def Orth {M : Type u} [Monoid M] {X Y : MS M} (f : X ⟶ Y) (T : MS M) : Prop :=
  Function.Bijective (fun g : Y ⟶ T => f ≫ g)

/-- `f : X -> Y` is a `C`-equivalence if every object in `C` is orthogonal to `f`. -/
def Eqv {M : Type u} [Monoid M] (C : MS M → Prop) {X Y : MS M} (f : X ⟶ Y) : Prop :=
  ∀ T, C T → Orth f T

/-- Orthogonal (candidate reflective) hull of `C`: objects orthogonal to every `C`-equivalence. -/
def Hull {M : Type u} [Monoid M] (C : MS M → Prop) (T : MS M) : Prop :=
  ∀ (X Y : MS M) (f : X ⟶ Y), Eqv C f → Orth f T

/-- Universal-arrow definition of reflectivity of a full subcategory `D` of `MS M`. -/
def Reflects {M : Type u} [Monoid M] (D : MS M → Prop) : Prop :=
  ∀ X : MS M, ∃ (Y : MS M) (f : X ⟶ Y), D Y ∧ Eqv D f

/-- Repleteness: `D` is closed under isomorphisms in `MS M`. -/
def Repl {M : Type u} [Monoid M] (D : MS M → Prop) : Prop :=
  ∀ {X Y : MS M}, (X ≅ Y) → D X → D Y

/-- Concrete small product of an indexed family `F : J -> MS M` in `MS M`. -/
def prodMS {M : Type u} [Monoid M] {J : Type u} (F : J → MS M) : MS M where
  V := ∀ j : J, (F j).V
  ρ :=
    { toFun := fun m => TypeCat.ofHom (fun x j => (F j).ρ m (x j))
      map_one' := by
        change (_ : (∀ j : J, (F j).V) ⟶ (∀ j : J, (F j).V)) = 𝟙 _
        ext x j
        exact ConcreteCategory.congr_hom (show (F j).ρ 1 = 𝟙 (F j).V from (F j).ρ.map_one) (x j)
      map_mul' := fun m₁ m₂ => by
        change (_ : (∀ j : J, (F j).V) ⟶ (∀ j : J, (F j).V)) = _
        ext x j
        exact ConcreteCategory.congr_hom
          (show (F j).ρ (m₁ * m₂) = (F j).ρ m₂ ≫ (F j).ρ m₁ from (F j).ρ.map_mul m₁ m₂) (x j) }

/-- Concrete equalizer of a parallel pair `u, v : X -> Y` in `MS M`. -/
def eqMS {M : Type u} [Monoid M] {X Y : MS M} (u v : X ⟶ Y) : MS M where
  V := { x : X.V // u.hom x = v.hom x }
  ρ :=
    { toFun := fun m => TypeCat.ofHom (fun x => ⟨X.ρ m x.1, by
        have hu : u.hom (X.ρ m x.1) = Y.ρ m (u.hom x.1) := ConcreteCategory.congr_hom (u.comm m) x.1
        have hv : v.hom (X.ρ m x.1) = Y.ρ m (v.hom x.1) := ConcreteCategory.congr_hom (v.comm m) x.1
        rw [hu, hv, x.2]⟩)
      map_one' := by
        change (_ : { x : X.V // u.hom x = v.hom x } ⟶ _) = 𝟙 _
        ext x
        exact ConcreteCategory.congr_hom (show X.ρ 1 = 𝟙 X.V from X.ρ.map_one) x.1
      map_mul' := fun m₁ m₂ => by
        change (_ : { x : X.V // u.hom x = v.hom x } ⟶ _) = _
        ext x
        exact ConcreteCategory.congr_hom
          (show X.ρ (m₁ * m₂) = X.ρ m₂ ≫ X.ρ m₁ from X.ρ.map_mul m₁ m₂) x.1 }

/-- `D` is closed under all small products `prodMS`. -/
def ClosedUnderProducts {M : Type u} [Monoid M] (D : MS M → Prop) : Prop :=
  ∀ (J : Type u) (F : J → MS M), (∀ j, D (F j)) → D (prodMS F)

/-- `D` is closed under all equalizers `eqMS`. -/
def ClosedUnderEqualizers {M : Type u} [Monoid M] (D : MS M → Prop) : Prop :=
  ∀ {X Y : MS M}, D X → D Y → ∀ (u v : X ⟶ Y), D (eqMS u v)

/-- Freyd's solution-set condition for a full subcategory `D` of `MS M`. -/
def SolutionSet {M : Type u} [Monoid M] (D : MS M → Prop) : Prop :=
  ∀ X : MS M, ∃ (J : Type u) (S : J → MS M), (∀ j, D (S j)) ∧
    ∀ Y : MS M, D Y → ∀ f : X ⟶ Y, ∃ (j : J) (g : X ⟶ S j) (h : S j ⟶ Y), f = g ≫ h

/-- The standard presheaf cogenerator `M -> ULift Bool` in `MS M`, with left `M`-action
`(m . phi) k = phi (k * m)`. -/
def cogenMS (M : Type u) [Monoid M] : MS M where
  V := M → ULift.{u} Bool
  ρ :=
    { toFun := fun m => TypeCat.ofHom (fun φ k => φ (k * m))
      map_one' := by
        change (_ : (M → ULift.{u} Bool) ⟶ _) = 𝟙 _
        ext φ k
        simp
      map_mul' := fun m₁ m₂ => by
        change (_ : (M → ULift.{u} Bool) ⟶ _) = _
        ext φ k
        simp [mul_assoc] }

/-- Reflective hulls of small families, Freyd's characterization of reflective subcategories of
`Set^M`, and explicit proper vs exhaustive reflective hulls (MathOverflow 260838). -/
theorem main :
    ∀ (M : Type u) [Monoid M],
      (∀ (I : Type u) (C : I → MS M),
        let S := Set.range C
        (∀ i, Hull S (C i)) ∧
        Repl (Hull S) ∧
        Reflects (Hull S) ∧
        (∀ D : MS M → Prop, Repl D → Reflects D → (∀ i, D (C i)) →
          ∀ T, Hull S T → D T)) ∧
      (∀ D : MS M → Prop, Repl D →
        (Reflects D ↔ ClosedUnderProducts D ∧ ClosedUnderEqualizers D ∧ SolutionSet D)) ∧
      (∀ C : MS M → Prop,
        (∀ T, C T → Hull C T) ∧
        Repl (Hull C) ∧
        ClosedUnderProducts (Hull C) ∧
        ClosedUnderEqualizers (Hull C) ∧
        (Reflects (Hull C) ↔ SolutionSet (Hull C)) ∧
        (Reflects (Hull C) →
          ∀ D : MS M → Prop, Repl D → Reflects D → (∀ T, C T → D T) →
            ∀ T, Hull C T → D T)) ∧
      ((∀ T : MS M, Hull (fun X => X = Action.trivial M (ULift.{u} Bool)) T ↔
          ∀ (m : M) (x : T.V), T.ρ m x = x) ∧
        Reflects (Hull (fun X => X = Action.trivial M (ULift.{u} Bool))) ∧
        ((∃ m : M, m ≠ 1) →
          ∃ T : MS M, ¬ Hull (fun X => X = Action.trivial M (ULift.{u} Bool)) T) ∧
        (∀ T : MS M, Hull (fun X => X = cogenMS M) T)) := by
  sorry

end OMA.S_mo_260838_c2
