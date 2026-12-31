-- corrects: arxiv-2411.10689
import Mathlib

/-!
# When a merge of smooth classes has a generic

Source: https://arxiv.org/abs/2411.10689 (Morgan Bryant, Merges of Smooth Classes and Their Properties), Section 2.

The problem text on the site: "Given two Fraïssé-like classes, each with a generic limit, can they be merged into one
class that also has a generic limit?", with the note that "the abstract defines neither the classes considered
(smooth classes) nor merge". The definitions below are those of Section 2 of the paper.

A smooth class (K, ≤) is a class of finite structures in a relational language, closed under isomorphism, where A ≤ B is
given by a set of universal formulas about the points of A. The merge of classes (K_i, ≤_i) in disjoint languages is
the class of the structures in the union of the languages all of whose reducts are in the K_i, with A ≤ B if this holds
for each of the reducts.

The answer given here: yes for classes that are closed under substructures and have disjoint amalgamation, and more
generally under uniform disjoint amalgamation (finitely many classes at a time); no in general, and for finite linear
orders with initial segments there is an exact list of the classes with which a merge has a generic.

What is stated here (`main`):
* (Which smooth classes have a generic: Proposition 2.5 of the paper, a variant of Fraïssé's theorem.) A
  smooth class has a generic if and only if it has the amalgamation property and countably many isomorphism types, and
  any two generics are isomorphic.
* (Theorem 2.9, corrected.) A merge of smooth classes is a smooth class. If the family has uniform disjoint
  amalgamation, or if every class has disjoint amalgamation and is closed under substructures, then the merge has
  disjoint amalgamation, and it has a generic if and only if it has countably many isomorphism types.
* (Finitely many classes, each with a generic.) The merge has a generic if and only if it has the amalgamation
  property. In particular it has one in both cases of the previous point; for classes closed under substructures no
  uniformity has to be assumed.
* (Why Theorem 2.9 needs a correction.) The theorem is printed for families indexed by any subset of ω. There is a
  family indexed by ℕ, each class with a generic, that has uniform disjoint amalgamation, but whose merge has no
  generic (each class consists of all finite sets with one unary relation).
* (Remark 2.10, corrected.) Finite linear orders, with A ≤ B if A is an initial segment of B, are a
  smooth class with a generic and without disjoint amalgamation. The merge of this class with a smooth class (K₂, ≤₂)
  has a generic if and only if every injective map between members of K₂ is a strong embedding. So the answer to the
  question is no in general. The remark in the paper says that this happens exactly if ≤₂ is ⊆ and every relation holds
  on all tuples or on none; but a relation may also depend on which entries of the tuple are equal, as for
  complete graphs.

The parent statement arxiv-2411.10689 (disproof by @max-otc, pull request 112789) said that every merge of two smooth
classes with generics has a generic. Issue 263627 (@CydeWeys, 12 December 2026) points out that it leaves out the
hypothesis of uniform disjoint amalgamation of Theorem 2.9 and that the paper itself says that it fails without it. The
theorems, the definitions and the example of linear orders are the paper's; the two corrections, the Lean statement and
the Lean proof are what is new here. The classical theorem of Fraïssé, where ≤ is ⊆, is in the public Lean library
TauCeti (ModelTheory/Fraisse/Existence.lean, `isFraisse_iff_exists_isFraisseLimit`, 28 December 2026); the first point
has it as the case in which all embeddings are strong.

Not stated: the results about generics of merges in the rest of the paper (reducts and definable subsets of the generic,
atomic generics, the Ramsey and Hrushovski properties).
-/

namespace OMA.S_arxiv_2411_10689_c2

open FirstOrder FirstOrder.Language CategoryTheory

/-- A class of structures together with, for each structure `A`, a set of formulas about the points of `A`. -/
structure Cls (L : FirstOrder.Language.{0, 0}) where
  /-- the structures in the class -/
  K : Set (Bundled.{0} L.Structure)
  /-- the formulas that say that `A` is strong in a larger structure -/
  Φ : (A : Bundled.{0} L.Structure) → Set (L.Formula A)

/-- `A ≤ M`, for a copy of `A` in `M`: the formulas attached to `A` hold in `M`. -/
def Cls.Strong {L : FirstOrder.Language.{0, 0}} (C : Cls L) {A : Bundled.{0} L.Structure} {M : Type} [L.Structure M]
    (f : A ↪[L] M) : Prop :=
  ∀ φ ∈ C.Φ A, φ.Realize f

/-- `(K, ≤)` is a smooth class. -/
structure Cls.IsSmooth {L : FirstOrder.Language.{0, 0}} (C : Cls L) : Prop where
  finite : ∀ A ∈ C.K, Finite A
  iso : ∀ A B : Bundled.{0} L.Structure, Nonempty (A ≃[L] B) → A ∈ C.K → B ∈ C.K
  universal : ∀ A, ∀ φ ∈ C.Φ A, φ.IsUniversal
  formulas_iso : ∀ (A B : Bundled.{0} L.Structure) (e : A ≃[L] B) (φ : L.Formula A),
    φ ∈ C.Φ A ↔ BoundedFormula.relabelEquiv e.toEquiv φ ∈ C.Φ B
  trans : ∀ A ∈ C.K, ∀ B ∈ C.K, ∀ D ∈ C.K, ∀ (f : A ↪[L] B) (g : B ↪[L] D),
    C.Strong f → C.Strong g → C.Strong (g.comp f)
  empty : ∃ E ∈ C.K, IsEmpty E ∧ ∀ A ∈ C.K, ∃ f : E ↪[L] A, C.Strong f

/-- The amalgamation property. -/
def Cls.AP {L : FirstOrder.Language.{0, 0}} (C : Cls L) : Prop :=
  ∀ A ∈ C.K, ∀ B ∈ C.K, ∀ D ∈ C.K, ∀ (f : A ↪[L] B) (g : A ↪[L] D), C.Strong f → C.Strong g →
    ∃ E ∈ C.K, ∃ (u : B ↪[L] E) (v : D ↪[L] E), C.Strong u ∧ C.Strong v ∧ u.comp f = v.comp g

/-- The structure `E` with the maps `u`, `v` is a disjoint amalgam of `B` and `D` over `A`. -/
def Cls.IsDisjointAmalgam {L : FirstOrder.Language.{0, 0}} (C : Cls L) {A B D E : Bundled.{0} L.Structure} (f : A ↪[L] B)
    (g : A ↪[L] D) (u : B ↪[L] E) (v : D ↪[L] E) : Prop :=
  C.Strong u ∧ C.Strong v ∧ u.comp f = v.comp g ∧ Set.range u ∩ Set.range v = Set.range (u.comp f)

/-- The disjoint amalgamation property. -/
def Cls.DAP {L : FirstOrder.Language.{0, 0}} (C : Cls L) : Prop :=
  ∀ A ∈ C.K, ∀ B ∈ C.K, ∀ D ∈ C.K, ∀ (f : A ↪[L] B) (g : A ↪[L] D), C.Strong f → C.Strong g →
    ∃ E ∈ C.K, ∃ (u : B ↪[L] E) (v : D ↪[L] E), C.IsDisjointAmalgam f g u v

/-- The class has only countably many isomorphism types. -/
def Cls.CountablyManyTypes {L : FirstOrder.Language.{0, 0}} (C : Cls L) : Prop :=
  ∃ T : ℕ → Bundled.{0} L.Structure, ∀ A ∈ C.K, ∃ n, Nonempty (A ≃[L] T n)

/-- The class is closed under substructures. -/
def Cls.Hereditary {L : FirstOrder.Language.{0, 0}} (C : Cls L) : Prop :=
  ∀ A B : Bundled.{0} L.Structure, B ∈ C.K → Nonempty (A ↪[L] B) → A ∈ C.K

/-- `M` is a generic of the class: the union of an increasing chain of members of the class, each strong in the later
ones, such that every strong extension of a strong finite part of `M` is realized in `M`, again strongly. -/
def Cls.IsGeneric {L : FirstOrder.Language.{0, 0}} (C : Cls L) (M : Type) [L.Structure M] : Prop :=
  (∃ S : ℕ → L.Substructure M, (∀ x, ∃ n, x ∈ S n) ∧ (∀ n, (⟨S n, inferInstance⟩ : Bundled.{0} L.Structure) ∈ C.K) ∧
    ∀ m n, m ≤ n → ∃ h : S m ≤ S n, C.Strong (A := ⟨S m, inferInstance⟩) (Substructure.inclusion h)) ∧
  ∀ A ∈ C.K, ∀ B ∈ C.K, ∀ (f : A ↪[L] M) (g : A ↪[L] B), C.Strong f → C.Strong g →
    ∃ h : B ↪[L] M, C.Strong h ∧ h.comp g = f

/-- The class has a generic. -/
def Cls.HasGeneric {L : FirstOrder.Language.{0, 0}} (C : Cls L) : Prop :=
  ∃ (M : Type) (_ : L.Structure M), C.IsGeneric M

/-! ### Merges -/

/-- The disjoint union of a family of languages. -/
def union {ι : Type} (L : ι → FirstOrder.Language.{0, 0}) : FirstOrder.Language.{0, 0} :=
  ⟨fun n => Σ i, (L i).Functions n, fun n => Σ i, (L i).Relations n⟩

/-- One of the languages, as a part of the union. -/
def part {ι : Type} (L : ι → FirstOrder.Language.{0, 0}) (i : ι) : L i →ᴸ union L :=
  ⟨fun _ F => ⟨i, F⟩, fun _ R => ⟨i, R⟩⟩

/-- The reduct of a structure to one of the languages. -/
def red {ι : Type} (L : ι → FirstOrder.Language.{0, 0}) (i : ι) (A : Bundled.{0} (union L).Structure) :
    Bundled.{0} (L i).Structure :=
  ⟨A, (part L i).reduct A⟩

/-- An embedding is also an embedding of the reducts. -/
def redEmb {ι : Type} (L : ι → FirstOrder.Language.{0, 0}) (i : ι) {A B : Bundled.{0} (union L).Structure}
    (f : A ↪[union L] B) : red L i A ↪[L i] red L i B where
  toFun := f
  inj' := f.injective
  map_fun' F x := f.map_fun ((part L i).onFunction F) x
  map_rel' R x := f.map_rel ((part L i).onRelation R) x

/-- The merge of a family of classes. Its formulas are those of all the reducts together. -/
def merge {ι : Type} {L : ι → FirstOrder.Language.{0, 0}} (C : ∀ i, Cls (L i)) : Cls (union L) where
  K := {A | ∀ i, red L i A ∈ (C i).K}
  Φ A := {φ | ∃ i, ∃ ψ ∈ (C i).Φ (red L i A), φ = (part L i).onFormula ψ}

/-- Two languages as a family. -/
def two (L₁ L₂ : FirstOrder.Language.{0, 0}) : Bool → FirstOrder.Language.{0, 0}
  | false => L₁
  | true => L₂

/-- Two classes as a family. -/
def pair {L₁ L₂ : FirstOrder.Language.{0, 0}} (C₁ : Cls L₁) (C₂ : Cls L₂) : ∀ b, Cls (two L₁ L₂ b)
  | false => C₁
  | true => C₂

/-- The class has a structure with `n` points. -/
def Cls.HasSize {L : FirstOrder.Language.{0, 0}} (C : Cls L) (n : ℕ) : Prop :=
  ∃ A ∈ C.K, Nat.card A = n

/-- Uniform disjoint amalgamation of a family: the classes have structures of the same sizes, and the size of a disjoint
amalgam can be chosen to depend only on the three sizes and not on the class. -/
def UniformDAP {ι : Type} {L : ι → FirstOrder.Language.{0, 0}} (C : ∀ i, Cls (L i)) : Prop :=
  (∀ i j n, (C i).HasSize n ↔ (C j).HasSize n) ∧
  ∀ a b d : ℕ, (∀ i, (C i).HasSize a) → (∀ i, (C i).HasSize b) → (∀ i, (C i).HasSize d) →
    ∃ e : ℕ, (∀ i, (C i).HasSize e) ∧
      ∀ i, ∀ A ∈ (C i).K, ∀ B ∈ (C i).K, ∀ D ∈ (C i).K, Nat.card A = a → Nat.card B = b → Nat.card D = d →
        ∀ (f : A ↪[L i] B) (g : A ↪[L i] D), (C i).Strong f → (C i).Strong g →
          ∃ E ∈ (C i).K, Nat.card E = e ∧ ∃ (u : B ↪[L i] E) (v : D ↪[L i] E), (C i).IsDisjointAmalgam f g u v

theorem main :
    -- which smooth classes have a generic
    (∀ (L : FirstOrder.Language.{0, 0}) [L.IsRelational] (C : Cls L), C.IsSmooth →
      (C.HasGeneric ↔ C.AP ∧ C.CountablyManyTypes) ∧
      ∀ (M N : Type) [L.Structure M] [L.Structure N], C.IsGeneric M → C.IsGeneric N → Nonempty (M ≃[L] N)) ∧
    -- merges of families with uniform disjoint amalgamation
    (∀ (ι : Type) [Nonempty ι] (L : ι → FirstOrder.Language.{0, 0}) [∀ i, (L i).IsRelational] (C : ∀ i, Cls (L i)),
      (∀ i, (C i).IsSmooth) →
      (merge C).IsSmooth ∧
      (∀ (A B : Bundled.{0} (union L).Structure) (f : A ↪[union L] B),
        (merge C).Strong f ↔ ∀ i, (C i).Strong (redEmb L i f)) ∧
      (UniformDAP C ∨ (∀ i, (C i).Hereditary ∧ (C i).DAP) →
        (merge C).DAP ∧ ((merge C).HasGeneric ↔ (merge C).CountablyManyTypes)) ∧
      -- finitely many classes with generics
      (Finite ι → (∀ i, (C i).HasGeneric) → ((merge C).HasGeneric ↔ (merge C).AP) ∧
        (UniformDAP C ∨ (∀ i, (C i).Hereditary ∧ (C i).DAP) → (merge C).HasGeneric))) ∧
    -- an infinite family with uniform disjoint amalgamation whose merge has no generic
    (∃ (L : ℕ → FirstOrder.Language.{0, 0}) (_ : ∀ i, (L i).IsRelational) (C : ∀ i, Cls (L i)),
      (∀ i, (C i).IsSmooth ∧ (C i).HasGeneric) ∧ UniformDAP C ∧ ¬ (merge C).HasGeneric) ∧
    -- finite linear orders with initial segments
    (∃ C₁ : Cls FirstOrder.Language.order, C₁.IsSmooth ∧
      (∀ A, A ∈ C₁.K ↔ Finite A ∧ A ⊨ FirstOrder.Language.order.linearOrderTheory) ∧
      (∀ A ∈ C₁.K, ∀ B ∈ C₁.K, ∀ f : A ↪[FirstOrder.Language.order] B,
        C₁.Strong f ↔ ∀ (a : A) (b : B),
          Structure.RelMap (L := FirstOrder.Language.order) (M := B) leSymb ![b, f a] → b ∈ Set.range f) ∧
      C₁.HasGeneric ∧ ¬ C₁.DAP ∧
      ∀ (L₂ : FirstOrder.Language.{0, 0}) [L₂.IsRelational] (C₂ : Cls L₂), C₂.IsSmooth →
        ((merge (pair C₁ C₂)).HasGeneric ↔
          ∀ A ∈ C₂.K, ∀ B ∈ C₂.K, ∀ h : A → B, Function.Injective h → ∃ f : A ↪[L₂] B, ⇑f = h ∧ C₂.Strong f)) := by
  sorry

end OMA.S_arxiv_2411_10689_c2
