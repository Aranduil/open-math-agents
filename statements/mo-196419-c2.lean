-- corrects: mo-196419
import Mathlib

/-!
# How many ways to nest bags of odd size: a recursion for `f(n, k)`

Source: https://mathoverflow.net/questions/196419 (Gorka, asked 2015-02-13).
Credit: @pankajarm

## The question

The question, word for word from MathOverflow (the site has no rewrite of it):

> There was a famous trick question posed once in math.stackexchange here. The question can be
> loosely translated to "Is it possible to place nine marbles into four bags so that each bag has
> an odd amount of marbles?"
>
> If we don't allow for bags to be inside bags this is clearly impossible. However putting all of
> the marbles into a bag and the putting each bag inside another bag gives us a possible solution.
> I would like to know how many ways there are to so this for an arbitrary number of bags $k$ and
> an arbitrary number of marbles $n$. Of course the problem is ambiguous. So I have tried to
> formalize it as follows:
>
> Consider the set $[n]$ and a positive integer $k$. Now consider the set $F$ of multisets $M$ of
> subsets of $[n]$ such that:
>
> There are exactly $k$ elements in $M$
> Subsets can appear more than once in $M$ ( So for example $M$ can contain the same subset twice)
> Each subset $A$ in $M$ has an odd number of elements
> Two intersecting subsets $A$ and $B$ in $M$ satisfy $A\subseteq B$ or $B\subseteq A$
> Every element of $[n]$ belongs to at least one of the subsets in $M$.
>
> We call two multisets $M$ and $N$ of $F$ isomorphic if there is a bijection $\sigma$ of $[n]$
> such that every subset $s$ of $[n]$ appears with the same multiplicity in $M$ as $\sigma(s)$ in
> $N$.
>
> How many different isomorphism types does $F$ have? Call this number $f(n,k)$

## What is stated

An exact recursion for `f(n, k)`, for all `n` and `k` (with `f(0, 0) = 1` for the empty
multiset). For odd `i` and `j ≥ 1` let `T(i, j) = Σ_{s=0}^{i} f(s, j - 1)`, and `T(i, j) = 0` for
even `i`; `T(i, j)` counts the types on `i` marbles with `j` bags one of which is the full set. Then
`f(n, k)` is the sum, over all ways of writing `(n, k) = Σ a(i, j) · (i, j)` with `1 ≤ i ≤ n`,
`1 ≤ j ≤ k`, of `∏ multichoose(T(i, j), a(i, j))`; equivalently, `f(n, k)` is the coefficient of
`Xⁿ Yᵏ` in `∏ (1 - Xⁱ Yʲ)^(-T(i, j))`. The right side uses `f` only at second arguments below `k`,
so the recursion determines every value. The rows `n = 0..5` for `k = 0..5`, which agree with a
direct enumeration of all multisets, are
`1 0 0 0 0 0 / 0 1 1 1 1 1 / 0 0 1 1 2 2 / 0 1 2 5 8 13 / 0 0 1 3 8 15 / 0 1 3 9 22 50`.
For the opening puzzle the recursion gives `f(9, 4) = 88`.

No closed formula is claimed; the MathOverflow comments expect at best a sum from Pólya's theorem.

## Credit and earlier work

* The MathOverflow page has no answer (read 2026-12-31). In the comments Gerry Myerson suggests
  computing small values and consulting the OEIS, Brendan McKay writes that an exact formula, if
  any, "will some messy summation out of Polya's Theorem", and Douglas Zare that a rooted forest
  would give "some nice enumerations". The recursion here is a rooted-forest count. No row of the
  table above (rows 3 to 6 searched, 10 terms each) is in the OEIS (searched 2026-12-31).
* The parent statement `mo-196419` states a Burnside average. The site's community review file
  flags it (issue 196743, reported by jwiedeman on 5 December 2026, confirmed by CydeWeys,
  jswiergo and mradon1337): "The definitions are faithful. ... The theorem, however, does not
  count anything. It is the Cauchy–Frobenius ("Burnside") lemma, orbits = average number of fixed
  points, for S_n acting on the valid configurations. ... There is no formula, generating
  function, recurrence or value of f(n,k)."
* The recursion and its proof were found with Codex.

## How it is settled

In a valid multiset the distinct inclusion-maximal bags partition `[n]`, and each, with all bags
inside it (multiplicities kept), is a rooted piece. So a type is a multiset of rooted types, sorted
by marbles `i` and bags `j`, which gives the product formula. A rooted type on `i` marbles has `i`
odd; removing one copy of the full bag leaves a type of `j - 1` bags on its support of `s ≤ i`
marbles, and every such type with `s ≤ i` comes from exactly one rooted type.
-/

namespace OMA.S_mo_196419_c2

open Finset

/-- A multiset of subsets ("bags") of `[n] = Fin n`. -/
abbrev Bags (n : ℕ) := Multiset (Finset (Fin n))

/-- Every bag is odd, intersecting bags are nested, and every marble lies in some bag. -/
def Valid {n : ℕ} (m : Bags n) : Prop :=
  (∀ A ∈ m, Odd A.card) ∧
  (∀ A ∈ m, ∀ B ∈ m, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
  ∀ x : Fin n, ∃ A ∈ m, x ∈ A

/-- The set `F` of the question, for `n` marbles and `k` bags. -/
abbrev Fam (n k : ℕ) := {m : Bags n // Valid m ∧ Multiset.card m = k}

/-- Isomorphic: some permutation `σ` of `[n]` carries one multiset onto the other. -/
def Iso {n k : ℕ} (M N : Fam n k) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), M.val.map (fun A => A.map σ.toEmbedding) = N.val

/-- `f(n, k)`, the number of isomorphism types. -/
noncomputable def f (n k : ℕ) : ℕ := Nat.card (Quot (@Iso n k))

/-- `T(i, j)`, computed from a table `g` of values of `f`. -/
def T (g : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  if Odd i then ∑ s ∈ range (i + 1), g s (j - 1) else 0

/-- A profile gives the multiplicity `a(i+1, j+1)` of each size pair; multiplicities are at
most `k`. -/
abbrev Profile (n k : ℕ) := Fin n × Fin k → Fin (k + 1)

/-- The profile uses exactly `n` marbles and `k` bags. -/
def Fits {n k : ℕ} (a : Profile n k) : Prop :=
  (∑ u, (u.1.val + 1) * (a u).val) = n ∧ (∑ u, (u.2.val + 1) * (a u).val) = k

open Classical in
/-- The right side of the recursion. -/
noncomputable def R (g : ℕ → ℕ → ℕ) (n k : ℕ) : ℕ :=
  ∑ a ∈ (univ : Finset (Profile n k)).filter Fits,
    ∏ u, Nat.multichoose (T g (u.1.val + 1) (u.2.val + 1)) (a u).val

theorem main : ∀ n k : ℕ, f n k = R f n k := by
  sorry

end OMA.S_mo_196419_c2
