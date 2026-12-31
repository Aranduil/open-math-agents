-- corrects: mo-301240
import Mathlib

/-!
Is there a model of set theory in which p < b < q?

Source: https://mathoverflow.net/questions/301240 (Alexander Osipov)
Credit: @gawydion
Formalization: AI-generated

Correction to the original formalization: ask for a model of ZFC and interpret all three
cardinal characteristics inside that model. A Q-set of size at least 𝔟 witnesses 𝔟 < 𝔮
for the threshold definition of 𝔮 in the question. We use Cantor space, identifying each
binary sequence with the set of its 1 positions. Every real Q-set embeds in Cantor space
by cuts at a countable dense subset of its complement, and Cantor space embeds in ℝ.

The language, ZF axioms and comparison by injections through `CardLE` are adapted from
@Pampasgras, `mo-82972.lean` (https://mathoverflow.net/questions/82972), under the
Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0). Changes include the
namespace, removal of the antichain question and addition of Choice and the predicates below.
-/

namespace OMA.S_mo_301240_c2

open FirstOrder

universe u

/-- The only non-logical symbol of set theory is the binary membership relation. -/
inductive MemSymbol : ℕ → Type
  | mem : MemSymbol 2

/-- The first-order language of set theory. Equality is a logical symbol. -/
def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := MemSymbol

section Model

/- `M` is the domain of the structure and `E x a` is read as: `x` is an element of `a`. -/
variable {M : Type u} (E : M → M → Prop)

/-- The structure `(M, E)` for the language of set theory. -/
abbrev setStructure : setLanguage.Structure M where
  funMap := fun f _ => Empty.elim f
  RelMap := fun r v => match r with
    | .mem => E (v 0) (v 1)

/-- The formula `φ` with free variables `0, …, n - 1` is true in `(M, E)` under the assignment `v`. -/
def Satisfies {n : ℕ} (φ : setLanguage.Formula (Fin n)) (v : Fin n → M) : Prop :=
  letI := setStructure E
  φ.Realize v

/-! ### Basic notions inside the model -/

/-- `a` has no elements. -/
def IsEmptySet (a : M) : Prop := ∀ x, ¬ E x a

/-- `a ⊆ b`. -/
def IsSubset (a b : M) : Prop := ∀ x, E x a → E x b

/-- `p = {a, b}`. -/
def IsPair (p a b : M) : Prop := ∀ x, E x p ↔ x = a ∨ x = b

/-- `s = a ∪ {a}`. -/
def IsSuccessor (s a : M) : Prop := ∀ x, E x s ↔ E x a ∨ x = a

/-- `a` contains the empty set and is closed under `x ↦ x ∪ {x}`. -/
def IsInductive (a : M) : Prop :=
  (∃ e, IsEmptySet E e ∧ E e a) ∧ ∀ x, E x a → ∃ s, IsSuccessor E s x ∧ E s a

/-- `p` is the Kuratowski ordered pair `(a, b) = {{a}, {a, b}}`. -/
def IsOrderedPair (p a b : M) : Prop :=
  ∃ l r, IsPair E l a a ∧ IsPair E r a b ∧ IsPair E p l r

/-- `(a, b) ∈ r`: the elements `a` and `b` are related by the binary relation `r` of the model. -/
def Related (r a b : M) : Prop := ∃ p, IsOrderedPair E p a b ∧ E p r

/-- `f` is a function with domain `a`: a set of ordered pairs with first coordinate in `a`, and every
element of `a` has exactly one value. -/
def IsFunctionOn (f a : M) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ IsOrderedPair E p x y) ∧ ∀ x, E x a → ∃! y, Related E f x y

/-- `f` is an injective function from `a` to `b`. -/
def IsInjection (f a b : M) : Prop :=
  IsFunctionOn E f a ∧ (∀ x y, Related E f x y → E y b) ∧
    ∀ x x' y, Related E f x y → Related E f x' y → x = x'

/-! ### The axioms of ZF -/

/-- Sets with the same elements are equal. -/
def Extensionality : Prop := ∀ a b, (∀ x, E x a ↔ E x b) → a = b

/-- There is a set without elements. -/
def EmptySet : Prop := ∃ a, IsEmptySet E a

/-- `{a, b}` exists. -/
def Pairing : Prop := ∀ a b, ∃ p, IsPair E p a b

/-- The union of the elements of `a` exists. -/
def Union : Prop := ∀ a, ∃ b, ∀ x, E x b ↔ ∃ y, E y a ∧ E x y

/-- The set of all subsets of `a` exists. -/
def PowerSet : Prop := ∀ a, ∃ b, ∀ x, E x b ↔ IsSubset E x a

/-- There is an inductive set. -/
def Infinity : Prop := ∃ a, IsInductive E a

/-- Every nonempty set has an element disjoint from it. -/
def Foundation : Prop := ∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y a → ¬ E y x

/-- For every first-order formula `φ`, all parameters `v` and every set `a`, the set
`{x ∈ a | φ(x, v)}` exists. Variable `0` of `φ` is the element, the other variables are parameters. -/
def Separation : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) (v : Fin n → M) (a : M),
    ∃ b, ∀ x, E x b ↔ E x a ∧ Satisfies E φ (Fin.cons x v)

/-- For every first-order formula `φ`, all parameters `v` and every set `a`: if for every `x ∈ a`
there is exactly one `y` with `φ(x, y, v)`, then the set of all these `y` exists. Variable `0` of `φ` is
the argument, variable `1` the value, the other variables are parameters. -/
def Replacement : Prop :=
  ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))) (v : Fin n → M) (a : M),
    (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y v))) →
      ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y v))

/-- `(M, E)` is a model of ZF. The axiom of choice is not among the axioms. -/
def ModelsZF : Prop :=
  Extensionality E ∧ EmptySet E ∧ Pairing E ∧ Union E ∧ PowerSet E ∧ Infinity E ∧ Foundation E ∧
    Separation E ∧ Replacement E

/-! ### Cardinals inside the model -/

/-- `|a| ≤ |b|`: some element of the model is an injection from `a` to `b`. -/
def CardLE (a b : M) : Prop := ∃ f, IsInjection E f a b

/-- Every set of nonempty sets admits a choice function belonging to the model. -/
def AxiomOfChoice : Prop :=
  ∀ a, (∀ x, E x a → ∃ y, E y x) →
    ∃ f, IsFunctionOn E f a ∧ ∀ x y, Related E f x y → E y x

/-- The model's ω is the least inductive set. On ω, membership is strict order. -/
def IsOmega (w : M) : Prop :=
  IsInductive E w ∧ ∀ a, IsInductive E a → IsSubset E w a

/-- An internally finite set injects into a natural number of the model. -/
def IsFiniteIn (w a : M) : Prop :=
  ∃ n, E n w ∧ CardLE E a n

/-- Every finite subfamily of F has intersection unbounded in ω. Singletons ensure that
each member is infinite. The empty intersection is taken relative to ω. -/
def HasSFIP (w F : M) : Prop :=
  (∀ A, E A F → IsSubset E A w) ∧
    ∀ G, IsSubset E G F → IsFiniteIn E w G →
      ∀ k, E k w → ∃ n, E n w ∧ E k n ∧ ∀ A, E A G → E n A

/-- An infinite P ⊆ ω for which P ∖ A is bounded in ω for each A ∈ F. -/
def HasPseudoIntersection (w F : M) : Prop :=
  ∃ P, IsSubset E P w ∧ ¬ IsFiniteIn E w P ∧
    ∀ A, E A F → ∃ k, E k w ∧ ∀ n, E n P → E k n → E n A

/-- A function ω → ω in the model. -/
def IsBairePoint (w f : M) : Prop :=
  IsFunctionOn E f w ∧ ∀ x y, Related E f x y → E y w

/-- For functions ω → ω, f(n) ≤ g(n) beyond some cutoff k. -/
def EventuallyLE (w f g : M) : Prop :=
  ∃ k, E k w ∧ ∀ n, E n w → E k n →
    ∀ a b, Related E f n a → Related E g n b → a = b ∨ E a b

/-- An unbounded family of functions under eventual domination. -/
def IsUnbounded (w B : M) : Prop :=
  (∀ f, E f B → IsBairePoint E w f) ∧
    ¬ ∃ g, IsBairePoint E w g ∧ ∀ f, E f B → EventuallyLE E w f g

/-- C is closed in X ⊆ 2^ω. Every x ∈ X ∖ C has an initial segment shared by no y ∈ C. -/
def IsRelativelyClosed (w X C : M) : Prop :=
  IsSubset E C X ∧
    ∀ x, E x X → ¬ E x C → ∃ n, E n w ∧
      ∀ y, E y C → ¬ (∀ i, E i n → (E i x ↔ E i y))

/-- Each subset of X is the union of an internal ω-sequence of relatively closed sets. -/
def IsQSet (w X : M) : Prop :=
  (∀ x, E x X → IsSubset E x w) ∧
    ∀ A, IsSubset E A X →
      ∃ s, IsFunctionOn E s w ∧
        (∀ n C, Related E s n C → IsRelativelyClosed E w X C) ∧
        ∀ x, E x A ↔ ∃ n C, Related E s n C ∧ E x C

end Model

/-- Is there a model of ZFC with 𝔭 < 𝔟 < 𝔮? B has least unbounded size, F witnesses
the strict lower inequality, and X witnesses the strict upper inequality. -/
theorem main : ∃ (M : Type) (E : M → M → Prop), ModelsZF E ∧ AxiomOfChoice E ∧
    ∃ w B, IsOmega E w ∧ IsUnbounded E w B ∧
      (∀ D, IsUnbounded E w D → CardLE E B D) ∧
      (∃ F, HasSFIP E w F ∧ ¬ HasPseudoIntersection E w F ∧
        CardLE E F B ∧ ¬ CardLE E B F) ∧
      ∃ X, IsQSet E w X ∧ CardLE E B X := by
  sorry

end OMA.S_mo_301240_c2
