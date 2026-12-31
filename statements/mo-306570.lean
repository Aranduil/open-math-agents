import Mathlib

/-!
# Turing degrees with non-isomorphic cocones

Source: https://mathoverflow.net/questions/306570
Problem: https://lefttosolve.com/p/mo-306570
Credit: @nlhoahiep

The cocone of a Turing degree `d` is the set of all degrees that do not compute `d`, ordered by
Turing reducibility. Are there two nonzero degrees whose cocones are not isomorphic as partial
orders?

Conventions:
* `Oracle` is the type of total functions `ℕ → ℕ`, preordered by Turing reducibility (Mathlib's
  `Nat.RecursiveIn`). Its antisymmetrization `Degree` is the usual partial order of the Turing
  degrees. Mathlib's own `TuringDegree` is not used because it also contains the degrees of
  partial functions, which would change the order in question.
* A degree is nonzero when it is not the least degree, `¬ IsBot d`.
* `Cocone d` consists of the `c` with `¬ d ≤ c`, so `d` itself is left out, as in the source. Only
  the order is kept, no joins or jumps.
* `main` states that such a pair exists. Its negation (all these cocones are isomorphic) answers
  the question too.
-/

namespace OMA.S_mo_306570

/-- Total functions on the natural numbers, used as oracles. -/
structure Oracle where
  /-- The underlying function. -/
  toFun : ℕ → ℕ

/-- `f ≤ g` when `f` is computable with the oracle `g`. -/
instance : Preorder Oracle where
  le f g := Nat.RecursiveIn {(g.toFun : ℕ →. ℕ)} (f.toFun : ℕ →. ℕ)
  le_refl _ := .oracle _ rfl
  le_trans _ _ _ hfg hgh := hfg.subst fun _ hk => by rw [Set.mem_singleton_iff.1 hk]; exact hgh

/-- The Turing degrees. -/
abbrev Degree : Type := Antisymmetrization Oracle (· ≤ ·)

/-- The degrees that do not compute `d`. -/
abbrev Cocone (d : Degree) : Type := {c : Degree // ¬ d ≤ c}

/-- Two nonzero Turing degrees have non-isomorphic cocones. -/
theorem main : ∃ d e : Degree, ¬ IsBot d ∧ ¬ IsBot e ∧ IsEmpty (Cocone d ≃o Cocone e) := by
  sorry

end OMA.S_mo_306570
