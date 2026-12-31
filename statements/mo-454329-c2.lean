-- corrects: mo-454329
import Mathlib

/-!
# A question on Giles Gardam's counterexample to the unit conjecture of Kaplansky

Source: https://mathoverflow.net/questions/454329
Credit: @pankajarm

**The question.** Gardam's counterexample to the unit conjecture (torsion-free `G`, field `F`: every unit of
`F[G]` is `c g` with `c ≠ 0` in `F`, `g ∈ G`) uses a torsion-free group `P` that is an extension
`1 → ℤ³ → P → ℤ/2 × ℤ/2 → 1`. Do other extensions of `ℤ³` by `ℤ/2 × ℤ/2` give counterexamples too?
A solution is either such a group (torsion-free, not isomorphic to Gardam's group), a field and an explicit
non-trivial unit, or a proof that no other extension of this type gives a counterexample.

**The answer is no**, and this is what `main` says. Gardam's group is
`P = ⟨a, b | b⁻¹ a² b = a⁻², a⁻¹ b² a = b⁻²⟩` (the Promislow or Hantzsche-Wendt group), written below as a
presented group on two generators. The theorem states one thing.

   Let `G` be any torsion-free group with a normal subgroup isomorphic to `ℤ³` and quotient isomorphic to
   `ℤ/2 × ℤ/2`. If `G` is not isomorphic to `P`, then for every field `F` every unit of the group ring `F[G]`
   is trivial. So `P` is the only group of this type that can violate the unit conjecture, over any field.

Gardam's theorem itself (`P` is torsion-free, is an extension of the stated type, and `F₂[P]` has a
non-trivial unit) is not part of the theorem and is not claimed here: it already has complete Lean 4 proofs
(see Earlier work). The proof file re-checks it as a separate lemma, only to confirm that the group `P`
written below is the group of the counterexample.

**Earlier work.** Gardam's unit is formalized already: S. Gadgil and A. Tadipatri, Formalizing Giles Gardam's
disproof of Kaplansky's Unit Conjecture (Polylean, CPP 2024), and the repository
github.com/yooeonwoo/kaplansky-unit-conjecture-disproof-lean (29 November 2026) give complete Lean 4 proofs
that Gardam's unit is a non-trivial unit. This edition claims only the theorem above and its Lean proof. Comments by the
user HJRW on the source page (11 September 2023) give the idea of the theorem: such groups are the fundamental groups of closed flat
3-manifolds, a counterexample cannot have infinite abelianization, and the Hantzsche-Wendt manifold is
the only closed flat 3-manifold with finite first homology (first Betti number 0). That last fact is part of
the classical classification of closed flat 3-manifolds into ten affine classes (W. Hantzsche and H. Wendt,
Math. Ann. 110 (1935); see J. A. Wolf, Spaces of Constant Curvature, Section 3.5). The proof here is a
self-contained formal proof that does not quote the classification.

**Scope.** Nothing is assumed about the action of the quotient on `ℤ³`: it may be trivial or non-faithful, and
the extension may be split or not (torsion-freeness is the only restriction, as in the question). Many other groups
are covered, for example `ℤ³` itself (over `2ℤ × 2ℤ × ℤ`) and Klein bottle group times `ℤ`. The group `G` and the
field `F` range over arbitrary universes and all characteristics.

**Conventions.** `MonoidAlgebra F G` is the group ring and `MonoidAlgebra.single g c` is the element `c g`.
Torsion-free means that no `g ≠ 1` has `g ^ n = 1` with `n > 0`. It is spelled out here because Mathlib's
`IsMulTorsionFree` (injectivity of the power maps) is a stronger condition for non-commutative groups.
`ℤ³` and `ℤ/2 × ℤ/2` are additive in Mathlib, so they are wrapped in `Multiplicative`.

**What was wrong with the former edition.** It only wrote down one family of affine maps of `ℤ³` with Klein four
quotient (in effect Gardam's own group) and checked that it is closed under composition and has no torsion. It
contained no group ring, no units, and no statement about other extensions, so it did not address the question.

PythonProgrammer77 (with Codex) posted a written answer to this question on 2026-12-28
(github.com/PythonProgrammer77/open-math-agents/blob/bb1e34476526/research/LTS-2026-12-27-Thousand/notes/mo-454329.md).
The answer gives the following. The example Z^3 with normal subgroup 2Z x 2Z x Z, whose group ring
is a Laurent polynomial ring with only trivial units, so the extension data alone do not force
nontrivial units. It has no Lean proof; this edition claims only its Lean proof.
-/

namespace OMA.S_mo_454329_c2

/-- No element other than `1` has finite order. -/
def TorsionFree (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∀ n : ℕ, 0 < n → g ^ n ≠ 1

/-- `G` is an extension `1 → ℤ³ → G → ℤ/2 × ℤ/2 → 1`: it has a normal subgroup isomorphic to `ℤ³` whose
quotient is isomorphic to `ℤ/2 × ℤ/2`. -/
def IsExtension (G : Type*) [Group G] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal),
    Nonempty (N ≃* Multiplicative (Fin 3 → ℤ)) ∧
    Nonempty (G ⧸ N ≃* Multiplicative (ZMod 2 × ZMod 2))

/-- The generator `a` of the free group on two letters. -/
def a : FreeGroup (Fin 2) := FreeGroup.of 0

/-- The generator `b` of the free group on two letters. -/
def b : FreeGroup (Fin 2) := FreeGroup.of 1

/-- Gardam's group `⟨a, b | b⁻¹ a² b = a⁻², a⁻¹ b² a = b⁻²⟩`; a relation `u = v` is given as the relator
`u * v⁻¹`. -/
abbrev GardamGroup : Type :=
  PresentedGroup
    ({b⁻¹ * a ^ 2 * b * ((a ^ 2)⁻¹)⁻¹, a⁻¹ * b ^ 2 * a * ((b ^ 2)⁻¹)⁻¹} : Set (FreeGroup (Fin 2)))

/-- The element `x` of the group ring `F[G]` is a trivial unit: `x = c g` with `c ≠ 0` in `F` and `g` in `G`. -/
def IsTrivialUnit {F G : Type*} [Field F] [Group G] (x : MonoidAlgebra F G) : Prop :=
  ∃ (g : G) (c : F), c ≠ 0 ∧ x = MonoidAlgebra.single g c

/-- No torsion-free extension of `ℤ³` by `ℤ/2 × ℤ/2` other than Gardam's group has a non-trivial unit
over any field. -/
theorem main :
    ∀ (G : Type*) [Group G], TorsionFree G → IsExtension G → ¬ Nonempty (G ≃* GardamGroup) →
      ∀ (F : Type*) [Field F] (u : (MonoidAlgebra F G)ˣ),
        IsTrivialUnit (u : MonoidAlgebra F G) := by
  sorry

end OMA.S_mo_454329_c2
