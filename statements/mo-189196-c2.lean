-- corrects: mo-189196
import Mathlib

/-!
# A poset whose Priestley topologies differ but are all isomorphic

Source: https://mathoverflow.net/questions/189196 (Dominic van der Zypen, asked 2014-12-08).
Credit: @pankajarm

## The question

The site shows, word for word:

> Is there a poset $(P,\le)$ that is weakly uniquely representable but not uniquely representable
> (in the sense of Priestley duality)?
>
> **Definitions.**
> - A *Priestley space* $(P,\tau,\le)$ is a compact topological space with a partial order that is
>   totally order-disconnected: if $x\not\le y$ there is a clopen up-set containing $x$ but not
>   $y$. Priestley duality assigns such a space $P(L)$ to each bounded distributive lattice $L$.
> - $(P,\le)$ is *representable* if some topology $\tau$ makes $(P,\tau,\le)$ a Priestley space.
> - It is *uniquely representable* if any two such topologies $\tau_1,\tau_2$ coincide.
> - It is *weakly uniquely representable* if for any two such topologies, $(P,\tau_1,\le)$ and
>   $(P,\tau_2,\le)$ are isomorphic Priestley spaces (there is a map
>   $\varphi:(P,\tau_1)\to(P,\tau_2)$ that is both a homeomorphism and an order-automorphism).

## What is stated

Yes. There is a poset `P` with two different Priestley topologies, such that any two Priestley
topologies on `P` (all of them, not only the two) are related by a map that is a homeomorphism and
an order automorphism. In the proof `P` is countable and has exactly two Priestley topologies,
exchanged by swapping two incomparable points; the theorem states only what the question asks.
A Priestley topology is written as: `P` compact, and for `a ≰ b` an open up-set with open
complement containing `a` and not `b`.

## Credit and earlier work

* The MathOverflow page has no answer and no comment (read 2026-12-31).
* The parent statement `mo-189196` states Birkhoff's theorem for finite distributive lattices. The
  site's open review file flags it (13 December 2026): "The question asks which posets are
  (uniquely) Priestley-representable, that is, carry a (unique) topology making them Priestley
  spaces. The Lean statement is Birkhoff's representation theorem for finite distributive lattices
  (isomorphic to down-sets of join-irreducibles), closed by Mathlib's OrderIso.lowerSetSupIrred.
  Infinite Priestley representability is not stated."
* Related work, abstracts only: M. Gehrke, Uniquely representable posets, Ann. New York Acad.
  Sci. 728 (1994), 32–40; H. A. Priestley, Intrinsic spectral topologies, same volume, 78–95. We
  claim no priority over anything in them.
* The construction and its proof were found with Codex.

## How it is settled

`P` has a chain `L_0 < L_1 < ... < l < r < ... < R_1 < R_0`, a bottom point `A` incomparable to
the `L_j` and `l`, a top point `B` incomparable to the `R_j` and `r`, two incomparable middle
points `u, v`, and sequences `X_i, Y_i` above `A` and below `B` with `X_i < Y_i`, `X_(i+1) < Y_i`,
above `L_j` and below `R_j` for indices up to about `i`. In any
Priestley topology `L_i → l` and `R_i → r`, and every cluster point of `X_i` or `Y_i` is `u` or `v`;
take a clopen up-set `U` containing `u` but not `v`. Along the indices where `X_i` (or `X_(i+1)`)
and `Y_i` lie on different sides of `U`, the first would tend to `v` and the second to `u`, which a
clopen up-set containing `v` but not `u` rules out. So membership in `U` is eventually constant
along both sequences, and both converge to the same one of `u`, `v`. So the topology is one of
two explicit ones, which differ (one has `{u}` open), and the swap of `u` and `v` carries one to the other.
-/

namespace OMA.S_mo_189196_c2

/-- `t` makes `(P, t, ≤)` a Priestley space: compact and totally order-disconnected. -/
def IsPriestley {P : Type} [PartialOrder P] (t : TopologicalSpace P) : Prop :=
  @IsCompact P t Set.univ ∧
    ∀ a b : P, ¬ a ≤ b → ∃ U : Set P, @IsOpen P t U ∧ @IsOpen P t Uᶜ ∧ IsUpperSet U ∧
      a ∈ U ∧ b ∉ U

/-- `(P, t, ≤)` and `(P, s, ≤)` are isomorphic Priestley spaces: some order automorphism of `P`
is a homeomorphism from `t` to `s`. -/
def IsoPriestley {P : Type} [PartialOrder P] (t s : TopologicalSpace P) : Prop :=
  ∃ φ : P ≃o P, @Continuous P P t s φ ∧ @Continuous P P s t φ.symm

theorem main : ∃ (P : Type) (_ : PartialOrder P),
    (∃ t s : TopologicalSpace P, IsPriestley t ∧ IsPriestley s ∧ t ≠ s) ∧
    (∀ t s : TopologicalSpace P, IsPriestley t → IsPriestley s → IsoPriestley t s) := by
  sorry

end OMA.S_mo_189196_c2
