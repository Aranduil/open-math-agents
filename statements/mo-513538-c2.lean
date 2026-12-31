-- corrects: mo-513538
import Mathlib

/-!
# An explicit local rule for the Fraisse limit of finite intersection-closed families of sets

Source: https://mathoverflow.net/questions/513538 (asked by Veronica Phan on 2026-07-24, last edited 2026-07-24).
Credit: @pankajarm

## The rule

Cut `ℕ` into the blocks `[s², (s + 1)²)`; the number `n` lies in block `Nat.sqrt n`. Each block
`s` carries a finite family `E_s` of finite sets, read off the binary digits of `s` (below). A
finite set `S ⊆ ℕ` belongs to `U` if and only if

  for every `n ∈ S`, with `s = Nat.sqrt n`, the part of `S` below `(s + 1)²` is either
  everything below `(s + 1)²`, or a member of `E_s` (and then `E_s` must be closed under
  intersection).

Nothing else enters: no stages, no history, no search.

Why "everything below `(s + 1)²`" is allowed. Without it, two members of `U` built in different
blocks need not lie in a common member (for example the new points of two blocks whose base is
empty): a member meeting block `s` is, up to block `s`, a set of `E_s`, which only involves the
base set of block `s` and its new points. The full initial
segments `[0, (s + 1)²)` are members of `U` (they are full at every block they meet), so every
finite set lies in a member, and they are what makes `U` the union of a chain of its finite
substructures.

The digits. The pairing is Mathlib's `Nat.pair a b = if a < b then b * b + a else a * a + a + b`,
with inverse `Nat.unpair`; write `s = Nat.pair c (Nat.pair j μ)`. Bit `i` of a number `m` is
`Nat.testBit m i`, the digit of `2^i` in base 2 (bit 0 is the last digit). The set `B_s` is
`{i < c : bit i of c is 1}`; all its elements are below `s²`, because `c ≤ s`. The new points of
the block are `s², s² + 1, ..., s² + j` (at most `2 s + 1` of them, so they lie in the block).
For `E_s`, list `B_s` in increasing order and then the new points, and number a subset of this
list by `∑ 2^p` over the positions `p` (counted from 0) of its elements; `E_s` consists of the
subsets whose number `N` has bit `N` of `μ` equal to 1. A block whose `E_s` is not closed under
intersection is simply unused: a member of `U` that meets it must contain everything below
`(s + 1)²`.

A small decoded example. `s = 81 = Nat.pair 0 (Nat.pair 0 3)`: `B_81 = ∅`, one new point
`6561 = 81²`, and `μ = 3` has bits 0 and 1, so `E_81 = {∅, {6561}}`; hence `{6561} ∈ U`.
`s = 6724 = Nat.pair 0 (Nat.pair 1 9)`: `B_6724 = ∅`, new points `45212176` and `45212177`, and
`μ = 9` has bits 0 and 3, so `E_6724 = {∅, {45212176, 45212177}}`; hence the pair is in `U`,
neither singleton is, and `{6561, 45212176}` is not (its part below `6725²` is not in
`E_6724`). This block is a copy of the family `{∅, {a, b}}`; like `{∅, {a, b, c}}`, it cannot be built
one point at a time, since no intermediate set is closed, and that is why a block may bring
several new points at once.

## The problem text on Left to Solve, word for word

> Give a "nice" explicit construction (comparable to the random-graph or binary-expansion descriptions of the Rado graph, not just the extension-property characterization) of the Fraïssé limit $\mathcal U$ of the class of finite intersection-closed families of sets described below, if it exists.
>
> **Definitions**
> - The class: finite families $\mathcal F$ of finite sets, closed under intersection, with $\varnothing\in\mathcal F$ and $\bigcup\mathcal F\in\mathcal F$.
> - An isomorphism $\mathcal A\to\mathcal B$ is a bijection $g\colon\bigcup\mathcal A\to\bigcup\mathcal B$ whose induced map on sets is a bijection $\mathcal A\to\mathcal B$.
> - $\mathcal G$ *contains* (embeds) $\mathcal F$ if some $S_{\mathcal F}\in\mathcal G$ has $\{S\in\mathcal G: S\subseteq S_{\mathcal F}\}\cong\mathcal F$.
>
> **Required properties of $\mathcal U$** (a countable intersection-closed family of finite sets), as the source finally states them after noting logical flaws in its first formulation:
> 1. Universality: every $\mathcal F$ in the class embeds in $\mathcal U$.
> 2. Ultrahomogeneity: for $A,B\in\mathcal U$, every isomorphism $\{S\in\mathcal U:S\subseteq A\}\to\{S\in\mathcal U:S\subseteq B\}$ extends to an automorphism of $\mathcal U$.
> 3. Extension: for $\mathcal F$ in the class, $A\in\mathcal F$, and an embedding of $\{S\in\mathcal F:S\subseteq A\}$ into $\mathcal U$ via $S_A\in\mathcal U$, there is $S_{\mathcal F}\in\mathcal U$ with $S_A\subseteq S_{\mathcal F}$ and $\{S\in\mathcal U:S\subseteq S_{\mathcal F}\}\cong\mathcal F$, extending it.
>
> **Note:** the source claims the class is a Fraïssé class, but a commenter (Emil Jeřábek) pointed out flaws in the first formulation; existence of $\mathcal U$ is part of the question.

## Embeddings and substructures, as in the question

A finite family of the class is `Family A`: a finite family of subsets of a finite `A ⊆ ℕ`,
closed under intersection, containing `∅` and `A = ⋃ F` (any finite family of finite sets is
isomorphic to one on natural numbers). The substructures of a family `U` of finite sets are its
principal parts `{S ∈ U : S ⊆ X}` for members `X ∈ U`. `LocalIso F U A X` is a bijection
`A → X` such that a subset of `A` is in `F` exactly when its image is in `U`; it then maps `F`
onto `{S ∈ U : S ⊆ X}`, so it is an isomorphism in the question's sense, and "`U` contains `F`"
means `Nonempty (LocalIso F U A X)` for some `X ∈ U`. An automorphism of `U` is a permutation
`σ` of `ℕ = ⋃ U` with `S ∈ U ↔ σ S ∈ U`. With these, `FraisseLimitProps U` below is the
question's list: universality (1), ultrahomogeneity (2) and extension (3), the extension
property taken in the form "an isomorphism from `{S ∈ F : S ⊆ A₀}` onto the part below `X₀`
extends to one from `F` onto the part below some `X ∈ U`" (then `X₀ ⊆ X` follows).

## What `main` states

1. For every coding, that is every sequence `s ↦ (B_s, k_s, E_s)` with `B_s` below the block,
   `k_s` new points `s², ..., s² + k_s - 1` inside it, and `E_s` a family on `B_s` and the new
   points, in which every finite admissible triple occurs (`IsCoding`), the family
   `ruleFamily E` given by the rule is closed under intersection, contains `∅`, covers every
   finite set, and is universal, ultrahomogeneous and has the extension property.
2. The binary coding above is a coding, and the explicit family `universalFamily`, decided by
   the Boolean `memUniversal`, is `ruleFamily` of it; membership is the rule, spelled out.
3. So `universalFamily` has all the properties the question asks for.
4. Any two families with `∅`, intersections, covering and the extension property are
   isomorphic by a permutation of `ℕ`, so `universalFamily` is the Fraisse limit and the class
   has one (the question leaves existence open).

Comparison, kept modest. The asker explains "nice" as "a description comparable in simplicity
and elegance to the usual descriptions of the Rado graph", and Alex Kruckman comments there
(2026-07-28): "I suspect there is no 'nice' description". This rule is explicit and local, but it
is longer than the one-line rule for the Rado graph; whether it is nice enough is a matter of
judgement. The rule is analogous to the binary description of the Rado graph,
where an edge `i < j` is a binary digit of `j`; here each block codes a finite family instead of
one bit, and membership of `S` is read off the digits of the numbers `Nat.sqrt n`, `n ∈ S`. The
analogue of the random graph itself is Infinilux's random Horn-rule model (see Earlier work).

Not stated here: a description without any coding of finite families into numbers. Like the
binary Rado graph, the rule lists every finite configuration somewhere in the digits; it is
explicit and local, not a closed formula in the sets themselves.

## Earlier work

- MathOverflow 513538 (asked by Veronica Phan on 2026-07-24 and last edited the same day, at
  15:27 UTC; after Emil Jerabek's comments of that day the asker gave the universality,
  ultrahomogeneity and extension properties their final form; 0 answers).
- Classical Fraisse theory and back-and-forth uniqueness (R. Fraisse, 1954; W. Hodges, Model
  Theory, Ch. 7); R. Rado, 1964, for the binary-digit description of the random graph.
- Upstream parent `mo-513538`: `statements/mo-513538.lean` (merged PR #140741 `@Ajaypal260`,
  2026-11-30 to 2026-12-03), proofs merged in PR #187235 (`@ddanila`, 2026-12-03 to 2026-12-06,
  the finite amalgam) and in batch PR #187327 (`@xor2k`, a shorter proof, 2026-12-03 to
  2026-12-10); open batch PR #186755 (`@green-notes`) and closed unmerged batch PR #187392
  (`@MattGaiser`). The parent asked only for existence, proved with `Classical.choose`.
- Review issue #235516 (opened by `@CydeWeys` on 2026-12-09, confirmed by `@jswiergo` and
  `@Cameron-Lyons`, closed 2026-12-29 and recorded in `content/community_review.json`). In its
  2026-12-15 comment `@Cameron-Lyons` sketched an executable construction by stages, decoding
  tasks from `(Nat.unpair i).1` and deciding membership of `X` at stage `1 + max(X ∪ {0})`, and
  reported a local Lean check without posting it.
- A stage-free random construction: Infinilux, repository `Infinilux/xiaoti-kuangzuo`, file
  `problems/random-intersection-families/paper/SupplementRandomIntersectionFamilies.md`
  (commit 59a34a42d6, 2026-12-27 18:40 UTC). It cuts `ℕ` into finite blocks, switches on Horn
  rules `U → j` (with `j` in no later block than `U`) independently at random, and takes the
  finite sets closed under the active rules; it gives a full written proof that almost surely
  this family has the extension property, is universal and ultrahomogeneous, and is unique up
  to isomorphism. Its Lean file `lean/HornClosure.lean` (commit af0041c780, 2026-12-30) proves
  only the deterministic closure properties (`∅`, intersections, finiteness, directedness,
  covering) and says that the rest is not formalized.

The rule above is different: deterministic, with membership read off the binary digits of the
block numbers `Nat.sqrt n`, `n ∈ S`. It was found independently, on 2026-12-30 (first tested by
program at 17:47 UTC), before we had seen that repository. This edition claims only the rule
and its Lean proof.
-/

namespace OMA.S_mo_513538_c2

/-- An intersection-closed family on the finite ground set `A` (as in the parent `mo-513538`). -/
structure Family (A : Finset ℕ) where
  members : Finset (Finset ℕ)
  empty_mem : ∅ ∈ members
  ground_mem : A ∈ members
  subset_ground : ∀ {S}, S ∈ members → S ⊆ A
  inter_mem : ∀ {S T}, S ∈ members → T ∈ members → S ∩ T ∈ members

/-- Identify two principal families by a bijection on the points of their anchors (as in the parent). -/
structure LocalIso (F G : Set (Finset ℕ)) (A B : Finset ℕ) where
  pointMap : ℕ → ℕ
  bijOn : Set.BijOn pointMap (A : Set ℕ) (B : Set ℕ)
  mem_iff : ∀ S : Finset ℕ, S ⊆ A → (S ∈ F ↔ S.image pointMap ∈ G)

/-- `∅`, intersections, covering of every finite set, and the extension property: the
hypotheses of the uniqueness theorem. -/
def FraisseAxioms (U : Set (Finset ℕ)) : Prop :=
  ∅ ∈ U ∧
  (∀ S ∈ U, ∀ T ∈ U, S ∩ T ∈ U) ∧
  (∀ A : Finset ℕ, ∃ C ∈ U, A ⊆ C) ∧
  (∀ (A : Finset ℕ) (F : Family A) (S : Finset ℕ), S ∈ F.members →
    ∀ B ∈ U, ∀ f : LocalIso (F.members : Set (Finset ℕ)) U S B,
      ∃ C ∈ U, ∃ g : LocalIso (F.members : Set (Finset ℕ)) U A C,
        Set.EqOn g.pointMap f.pointMap (S : Set ℕ))

/-- The question's properties: `FraisseAxioms` (which include (3) extension), (1) universality
and (2) ultrahomogeneity with an automorphism that is a permutation of `ℕ`. -/
def FraisseLimitProps (U : Set (Finset ℕ)) : Prop :=
  FraisseAxioms U ∧
  (∀ (A : Finset ℕ) (F : Family A),
    ∃ B ∈ U, Nonempty (LocalIso (F.members : Set (Finset ℕ)) U A B)) ∧
  (∀ A ∈ U, ∀ B ∈ U, ∀ f : LocalIso U U A B,
    ∃ σ : Equiv.Perm ℕ, Set.EqOn σ f.pointMap (A : Set ℕ) ∧
      ∀ S : Finset ℕ, S ∈ U ↔ S.image σ ∈ U)

/-- The end `(s + 1) * (s + 1)` of the block `s = Nat.sqrt n` of `n`. -/
def cut (n : ℕ) : ℕ := (Nat.sqrt n + 1) * (Nat.sqrt n + 1)

/-- The family given by the local rule for the block families `E`: for every `n ∈ S`, the part
of `S` below `cut n` has `cut n` elements (it is all of `[0, cut n)`), or `E (Nat.sqrt n)` is
closed under intersection and contains that part. -/
def ruleFamily (E : ℕ → Finset (Finset ℕ)) : Set (Finset ℕ) :=
  {S : Finset ℕ | ∀ n ∈ S,
    (S.filter (· < cut n)).card = cut n ∨
      ((∀ X ∈ E (Nat.sqrt n), ∀ Y ∈ E (Nat.sqrt n), X ∩ Y ∈ E (Nat.sqrt n)) ∧
        S.filter (· < cut n) ∈ E (Nat.sqrt n))}

/-- A template `T` (pairs `(X, Y)` of an old part and the offsets of new points) placed at block
`s`: the sets `X ∪ {s * s + y : y ∈ Y}`. -/
def place (s : ℕ) (T : Finset (Finset ℕ × Finset ℕ)) : Finset (Finset ℕ) :=
  T.image (fun p => p.1 ∪ p.2.image (s * s + ·))

/-- A coding: block `s` has a base `base s` below `s * s`, `size s` new points
`s * s, ..., s * s + size s - 1` inside the block, a family `fam s` of subsets of the base and
the new points, and every admissible finite triple (a finite base `B`, `k ≥ 1` new points, any
template on `B` and `{0, ..., k - 1}`) occurs at some block. -/
def IsCoding (base : ℕ → Finset ℕ) (size : ℕ → ℕ) (fam : ℕ → Finset (Finset ℕ)) : Prop :=
  (∀ s, base s ⊆ Finset.range (s * s)) ∧
  (∀ s, 1 ≤ size s ∧ size s ≤ 2 * s + 1) ∧
  (∀ s, ∀ X ∈ fam s, X ⊆ base s ∪ Finset.Ico (s * s) (s * s + size s)) ∧
  (∀ (B : Finset ℕ) (k : ℕ) (T : Finset (Finset ℕ × Finset ℕ)), 1 ≤ k →
    (∀ p ∈ T, p.1 ⊆ B ∧ p.2 ⊆ Finset.range k) →
    ∃ s, base s = B ∧ size s = k ∧ fam s = place s T)

/-- The finite set whose elements are the positions of the binary digits 1 of `b`. -/
def decodeFinset (b : ℕ) : Finset ℕ :=
  (Finset.range b).filter (fun i => b.testBit i)

/-- The entries of `elems` at the positions of the binary digits 1 of `j`. -/
def subsetOfMask (elems : List ℕ) (j : ℕ) : Finset ℕ :=
  ((Finset.range elems.length).filter (fun i => j.testBit i)).image (fun i => elems.getD i 0)

/-- The subsets of `elems` listed by the binary digits 1 of `mask`. -/
def decodeFamily (elems : List ℕ) (mask : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (2 ^ elems.length)).filter (fun j => mask.testBit j)).image (subsetOfMask elems)

/-- The binary coding, base: `B_s` from the first coordinate `c` of `Nat.unpair s`. -/
def blockBase (s : ℕ) : Finset ℕ := decodeFinset (Nat.unpair s).1

/-- The binary coding, size: `j + 1` new points. -/
def blockSize (s : ℕ) : ℕ := (Nat.unpair (Nat.unpair s).2).1 + 1

/-- The list `B_s` in increasing order, then the new points `s * s, ..., s * s + j`. -/
def blockElems (s : ℕ) : List ℕ :=
  (blockBase s).sort (· ≤ ·) ++ List.range' (s * s) (blockSize s)

/-- The binary coding, family: `E_s` listed by the binary digits of `μ`. -/
def blockFamily (s : ℕ) : Finset (Finset ℕ) :=
  decodeFamily (blockElems s) (Nat.unpair (Nat.unpair s).2).2

/-- The explicit Boolean test of the rule for the binary coding. -/
def memUniversal (S : Finset ℕ) : Bool :=
  decide (∀ n ∈ S,
    (S.filter (· < cut n)).card = cut n ∨
      ((∀ X ∈ blockFamily (Nat.sqrt n), ∀ Y ∈ blockFamily (Nat.sqrt n),
          X ∩ Y ∈ blockFamily (Nat.sqrt n)) ∧
        S.filter (· < cut n) ∈ blockFamily (Nat.sqrt n)))

/-- The explicit family: the finite sets that pass the test. -/
def universalFamily : Set (Finset ℕ) :=
  {S : Finset ℕ | memUniversal S = true}

/-- (1) the rule gives the Fraisse limit for every coding; (2) the binary coding is a coding,
`universalFamily` is its rule family, and membership is the rule spelled out; (3) hence
`universalFamily` has the question's properties; (4) uniqueness up to a permutation of `ℕ`. -/
theorem main :
    (∀ (base : ℕ → Finset ℕ) (size : ℕ → ℕ) (fam : ℕ → Finset (Finset ℕ)),
      IsCoding base size fam → FraisseLimitProps (ruleFamily fam)) ∧
    (IsCoding blockBase blockSize blockFamily ∧
      universalFamily = ruleFamily blockFamily ∧
      ∀ S : Finset ℕ, S ∈ universalFamily ↔
        ∀ n ∈ S,
          (S.filter (· < cut n)).card = cut n ∨
            ((∀ X ∈ blockFamily (Nat.sqrt n), ∀ Y ∈ blockFamily (Nat.sqrt n),
                X ∩ Y ∈ blockFamily (Nat.sqrt n)) ∧
              S.filter (· < cut n) ∈ blockFamily (Nat.sqrt n))) ∧
    FraisseLimitProps universalFamily ∧
    (∀ U₁ U₂ : Set (Finset ℕ), FraisseAxioms U₁ → FraisseAxioms U₂ →
      ∃ σ : Equiv.Perm ℕ, ∀ S : Finset ℕ, S ∈ U₁ ↔ S.image σ ∈ U₂) := by
  sorry

end OMA.S_mo_513538_c2
