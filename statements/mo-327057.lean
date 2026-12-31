import Mathlib

/-!
# Is Peano arithmetic with a largest number finitely axiomatizable?

Source: https://mathoverflow.net/questions/327057
Problem: https://lefttosolve.com/p/mo-327057
Credit: @nlhoahiep

`PA^top` is Peano arithmetic with unboundedness replaced by the existence of a largest number.
Addition and multiplication are partial, so they are treated as relations. Is `PA^top` finitely
axiomatizable?

Conventions:
* The language has the relations `x ≤ y`, `x + y = z` and `x * y = z`. The order is definable from
  addition, so having it as a symbol does not affect finite axiomatizability.
* `IsPATop M` lists the axioms: `≤` is a linear order with a least and a largest element in which
  every element but the largest has an immediate successor; the usual recursion equations for `+` and
  `*`, where a sum or product exists only when it does not exceed the largest number; and induction
  for all first-order formulas with parameters.
* Finitely axiomatizable: some finite set of sentences has exactly the same models.
* `main` states that it is not, which is what the source expects. Its negation answers the question
  too. The second question of the source, on extensions with new predicates, is not included.
-/

namespace OMA.S_mo_327057

open FirstOrder

/-- The relation symbols. -/
inductive Rel : ℕ → Type
  | le : Rel 2
  | add : Rel 3
  | mul : Rel 3

/-- The relational language of arithmetic. -/
def arith : Language := ⟨fun _ => Empty, Rel⟩

variable {M : Type} [arith.Structure M]

/-- `x ≤ y`. -/
def Le (x y : M) : Prop := Language.Structure.RelMap (L := arith) Rel.le ![x, y]

/-- `x + y = z`. -/
def Add (x y z : M) : Prop := Language.Structure.RelMap (L := arith) Rel.add ![x, y, z]

/-- `x * y = z`. -/
def Mul (x y z : M) : Prop := Language.Structure.RelMap (L := arith) Rel.mul ![x, y, z]

/-- `z` is the least element. -/
def IsZero (z : M) : Prop := ∀ x, Le z x

/-- `y` is the immediate successor of `x`. -/
def IsSucc (x y : M) : Prop := x ≠ y ∧ Le x y ∧ ∀ w, Le x w → w ≠ x → Le y w

variable (M) in
/-- `M` is a model of `PA^top`. -/
structure IsPATop : Prop where
  le_refl (x : M) : Le x x
  le_trans (x y z : M) : Le x y → Le y z → Le x z
  le_antisymm (x y : M) : Le x y → Le y x → x = y
  le_total (x y : M) : Le x y ∨ Le y x
  exists_zero : ∃ z : M, IsZero z
  exists_top : ∃ t : M, ∀ x, Le x t
  exists_succ (x : M) : (∃ y, ¬ Le y x) → ∃ y, IsSucc x y
  add_zero (x z w : M) : IsZero z → (Add x z w ↔ w = x)
  add_succ (x y y' w : M) : IsSucc y y' → (Add x y' w ↔ ∃ v, Add x y v ∧ IsSucc v w)
  mul_zero (x z w : M) : IsZero z → (Mul x z w ↔ w = z)
  mul_succ (x y y' w : M) : IsSucc y y' → (Mul x y' w ↔ ∃ v, Mul x y v ∧ Add v x w)
  /-- Induction for the formula `φ` in the first variable, with parameters `p`. -/
  induction (k : ℕ) (φ : arith.Formula (Fin (k + 1))) (p : Fin k → M) :
    (∀ z, IsZero z → φ.Realize (Fin.cons z p : Fin (k + 1) → M)) →
    (∀ x y, IsSucc x y → φ.Realize (Fin.cons x p : Fin (k + 1) → M) →
      φ.Realize (Fin.cons y p : Fin (k + 1) → M)) →
    ∀ x, φ.Realize (Fin.cons x p : Fin (k + 1) → M)

/-- No finite set of sentences has exactly the models of `PA^top`. -/
theorem main : ¬ ∃ T : arith.Theory, T.Finite ∧
    ∀ (M : Type) [arith.Structure M] [Nonempty M], M ⊨ T ↔ IsPATop M := by
  sorry

end OMA.S_mo_327057
