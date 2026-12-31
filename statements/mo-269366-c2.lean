-- corrects: mo-269366
import Mathlib

/-!
# Total preorders on nonzero vectors of naturals with the seesaw property

Source: https://mathoverflow.net/questions/269366

Question (MathOverflow 269366, 2017). Describe all linear orders, or even just the preorders,
`≤` on `ℕ^k \ {0}` (with `k > 0`) such that for all `a, b ∈ ℕ^k \ {0}`
`min {a, b} ≤ a + b ≤ max {a, b}`, where the sum is taken componentwise. The asker adds that the
last pages of Gorodentsev and Kuleshov, On finest and modular t-stabilities, give a vague
solution by continuous families of irrational hyperplanes.

What the earlier edition `mo-269366` stated. Only that no linear order has the property (take
`b = a`). The site's review of 30 November 2026 marks this as the degenerate case and asks for
the preorder reading; the site's problem text asks for an explicit classification with a proof
that each listed order has the property and that no other does. This edition states that
classification for total preorders. Preorders that are not total are left out, because `min`
and `max` are not defined for incomparable elements.

`main` has three parts.

1. No linear order has the property, for any `k > 0`. This is the earlier edition's statement,
   kept so that the linear case is answered here too.
2. The classification. A relation `r` on `ℕ^k \ {0}` is a total preorder with the seesaw
   property (`Seesaw r`) exactly when there is a family `F` of subsets of `ℕ^k \ {0}`, any two of
   them comparable by inclusion, each of them a lexicographic half-space (`IsLexCut`), such that
   `r a b` holds if and only if every member of `F` that contains `b` contains `a`. A
   lexicographic half-space is given by at most `k` real linear forms `f 0, f 1, ...` on `ℝ^k`:
   it is the set of `a` whose vector of values `(f 0 a, f 1 a, ...)` is `< 0`, or the set where
   it is `≤ 0`, in the lexicographic order of `ℝ^m` (first form most significant). With one form
   this is the part of `ℕ^k \ {0}` on one side of a hyperplane through the origin, open or
   closed; the further forms say what happens on the hyperplane itself. So the seesaw total
   preorders are exactly the nested families of such half-spaces, which is the precise form of
   the families of hyperplanes of the cited paper.
3. For every `k` there is a seesaw total preorder in which `a` and `b` are equivalent only when
   they are proportional. So a linear order exists as soon as proportional vectors are
   identified, although part 1 says none exists on the vectors themselves.

Conventions:
* `ℕ^k \ {0}` is the type `NZ k` of functions `Fin k → ℕ` that are not identically zero, and
  `add a b` is the componentwise sum, both as in the earlier edition.
* For a total preorder `r` (read `r a b` as `a ≤ b`) the condition
  `min {a, b} ≤ a + b ≤ max {a, b}` is stated as: if `r a b` then `r a (a + b)` and
  `r (a + b) b`. When `a` and `b` are equivalent both choices of `min` and `max` give the same
  condition.
* `forms f a` is the vector of values at `a` of the linear forms with coefficient rows `f i`.
* `toLex` puts a vector of `Fin m → ℝ` into Mathlib's lexicographic order `Lex (Fin m → ℝ)`, in
  which `x < y` means that `x i < y i` at the first index `i` where they differ. For `m = 0`
  the two kinds of half-space are the empty set and all of `ℕ^k \ {0}`.
* Part 2 holds for `k = 0` as well, where `NZ 0` is empty.
* The family `F` in part 2 is not a unique parameter: one preorder can come from several
  families. One family that always works is the family of lower sets `{a | a ≤ c}`, `c` in
  `ℕ^k \ {0}`; the proof shows that each of them is a lexicographic half-space.

Earlier work.
* Liviu Nicolaescu's comment on the page (`a ≤ 2a ≤ a`) and Emil Jeřábek's comment
  (`a ≤ na ≤ a` for all positive `n`) show that no linear order exists and that proportional
  vectors are equivalent in every such preorder. There is no answer post on the page.
* Part 1 was proved in Lean by GitHub user marcusbuffett (`proofs/mo-269366.lean` on main,
  pull request 76402 of lefttosolve2/open-math-agents), from the same comment.
* A. L. Gorodentsev and S. A. Kuleshov, On finest and modular t-stabilities (Max Planck
  Institute for Mathematics preprint 2005-6; the paper cited in the question), section 7.2,
  sketch the picture for three generators: the seesaw property orients the rational arcs of a
  triangle, the preorders correspond to continuous families of irrational lines that do not meet
  inside the triangle, and for more generators the lines become hyperplanes. The paper gives no
  formal statement of the general case.
* That two complementary convex sets are separated by a lexicographic family of linear forms is
  classical in the theory of hemispaces (M. Lassak, Convex half-spaces, Fund. Math. 120 (1984);
  J.-E. Martínez-Legaz and I. Singer, The structure of hemispaces in `ℝ^n`, Linear Algebra
  Appl. 110 (1988)). Part 2 is that description carried to `ℕ^k \ {0}` and combined with the
  remark that the lower sets of a seesaw preorder and their complements are closed under
  addition.
-/

namespace OMA.S_mo_269366_c2

/-- The nonzero vectors in `ℕ^k`. -/
def NZ (k : ℕ) : Type := {a : Fin k → ℕ // a ≠ 0}

/-- Componentwise sum of two nonzero vectors. -/
def add {k : ℕ} (a b : NZ k) : NZ k :=
  ⟨a.1 + b.1, fun h => a.2 (funext fun i => Nat.eq_zero_of_add_eq_zero_right (congrFun h i))⟩

/-- `r` is a total preorder on `ℕ^k \ {0}` (read `r a b` as `a ≤ b`) with the seesaw property:
if `a ≤ b` then `a ≤ a + b ≤ b`. -/
def Seesaw {k : ℕ} (r : NZ k → NZ k → Prop) : Prop :=
  (∀ a b, r a b ∨ r b a) ∧ (∀ a b c, r a b → r b c → r a c) ∧
    ∀ a b, r a b → r a (add a b) ∧ r (add a b) b

/-- The values at `a` of the `m` real linear forms on `ℝ^k` whose coefficient rows are `f i`. -/
def forms {k m : ℕ} (f : Fin m → Fin k → ℝ) (a : NZ k) : Fin m → ℝ :=
  fun i => ∑ j, f i j * (a.1 j : ℝ)

/-- `D` is a lexicographic half-space of `ℕ^k \ {0}`: for some `m ≤ k` real linear forms it is
the set where the vector of their values is lexicographically negative, or the set where it is
lexicographically nonpositive. -/
def IsLexCut {k : ℕ} (D : Set (NZ k)) : Prop :=
  ∃ (m : ℕ) (f : Fin m → Fin k → ℝ), m ≤ k ∧
    (D = {a | toLex (forms f a) < 0} ∨ D = {a | toLex (forms f a) ≤ 0})

/-- (1) No linear order on `ℕ^k \ {0}`, `k > 0`, has `min {a, b} ≤ a + b ≤ max {a, b}`.
(2) The total preorders with the seesaw property are exactly those given by a family of
lexicographic half-spaces that is totally ordered by inclusion, `a ≤ b` meaning that every
member containing `b` contains `a`.
(3) For every `k` some seesaw total preorder identifies only proportional vectors. -/
theorem main :
    (∀ k : ℕ, 0 < k → ∀ [LinearOrder (NZ k)],
      ¬ ∀ a b : NZ k, min a b ≤ add a b ∧ add a b ≤ max a b) ∧
    (∀ (k : ℕ) (r : NZ k → NZ k → Prop), Seesaw r ↔
      ∃ F : Set (Set (NZ k)), (∀ D ∈ F, IsLexCut D) ∧
        (∀ D ∈ F, ∀ D' ∈ F, D ⊆ D' ∨ D' ⊆ D) ∧
        ∀ a b, r a b ↔ ∀ D ∈ F, b ∈ D → a ∈ D) ∧
    (∀ k : ℕ, ∃ r : NZ k → NZ k → Prop, Seesaw r ∧
      ∀ a b, (r a b ∧ r b a) ↔ ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p • a.1 = q • b.1) := by
  sorry

end OMA.S_mo_269366_c2
