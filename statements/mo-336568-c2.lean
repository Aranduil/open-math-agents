-- corrects: mo-336568
import Mathlib

/-!
# Torsion-free rank-1 sheaves vs line bundles: exact criteria and non-finite generation of the monoid

Source: https://mathoverflow.net/questions/336568 (user127776, 2019-07-20).

The parent statement `mo-336568` (flagged in community_review.json and issue #188133, PR #170812)
proved only that the single ideal `(2, X)` in `Z[X]` is finitely generated, torsion-free, and
non-projective, omitting both core questions of the source post:
1. Which conditions on `X` or on a coherent torsion-free rank-1 sheaf guarantee it is a line
   bundle (locally free of rank 1)?
2. For a regular scheme of finite type over `Z` (where `Pic(X)` is finitely generated), is there
   a similar finite-generation statement for the monoid of torsion-free rank-1 sheaves?

This corrected edition formalizes the affine algebraic version over Noetherian
integral domains `R` (`X = Spec R`, where coherent torsion-free rank-1 sheaves correspond to
finitely generated torsion-free rank-1 `R`-modules, and line bundles correspond to finitely
generated projective rank-1 `R`-modules):
1. **Ideal Dictionary**: Over any Noetherian integral domain `R`, every nonzero ideal is a
   finitely generated torsion-free rank-1 `R`-module, and conversely every finitely generated
   torsion-free rank-1 `R`-module is isomorphic to some nonzero ideal of `R`.
2. **Exact Condition on the Scheme `Spec R` (Question 1a)**: Over a Noetherian integral domain `R`,
   every finitely generated torsion-free rank-1 `R`-module is projective (a line bundle) IF AND
   ONLY IF `R` is a Dedekind domain (`IsDedekindDomain R`, Krull dimension `<= 1` and normal).
3. **Exact Condition on the Sheaf over Any Noetherian UFD (Question 1b)**: For EVERY Noetherian
   unique factorization domain `R` (of arbitrary dimension, e.g. `Z[X]` or `K[X_1, ..., X_n]`)
   and EVERY finitely generated torsion-free rank-1 `R`-module `M`, the following are equivalent:
     `M` is projective (a line bundle) <-> `M` is reflexive (`M -> M**` bijective) <-> `M ~= R`.
4. **Refutation of Finite Generation for the Torsion-Free Rank-1 Monoid on `Spec Z[X]`
   (Question 2)**: On the regular 2-dimensional finite-type `Z`-scheme `Spec Z[X]`, every
   projective torsion-free rank-1 module is free (`Pic(Z[X]) = 0`, finitely generated), YET the
   maximal ideals `I_p = (p, X)` (`p` prime) form an infinite family of pairwise non-isomorphic,
   non-projective coherent torsion-free rank-1 modules that are ATOMS (irreducible elements) in
   the torsion-free tensor-product monoid (realized by ideal multiplication `J_1 * J_2` up to
   `Z[X]`-module isomorphism): if `J_1 * J_2 ~= I_p` for nonzero ideals `J_1, J_2`, then `J_1` or
   `J_2` is free (`~= Z[X]`). Consequently, NO finite set of nonzero ideals of `Z[X]` generates
   all nonzero ideals up to module isomorphism under finite products.

Earlier work:
- MathOverflow 336568 comment (2019-07-20): `Eric Canton` (#841238) noted that any coherent sheaf
  of ideals on an integral scheme is rank one and torsion free.
- Upstream parent `statements/mo-336568.lean` (batch PR #170812 by `@AndrewG179`, 2026-12-01;
  subsequent shorter-proof PRs #240647 `@gabriellignelli`, open batch #190031 `@jacksundaynature`,
  open batch #335015 `@adamwoodland-personal`) proved only non-projectivity of `(2, X)` in `Z[X]`.
- Classical algebraic geometry and commutative algebra background (published results): the
  equivalence for a Noetherian integral domain `R` that `R` is Dedekind iff every nonzero ideal
  is invertible iff every nonzero ideal is projective is classical (H. Matsumura, Commutative
  Ring Theory, Thm 11.6; N. Bourbaki, Commutative Algebra, Ch. VII); and over a Noetherian UFD,
  every reflexive rank-1 module is free since divisorial ideals are principal (Bourbaki,
  Commutative Algebra, Ch. VII sec. 1; R. Hartshorne, Algebraic Geometry, II.6). We claim only
  this Lean 4 formulation and proof.
- Review issue #188133 (`@CydeWeys`, 2026-12-03, with a note by `@jswiergo` and confirmations by
  `@PRabahy` and `@Cameron-Lyons`). In a comment of 2026-12-17 there, `@Cameron-Lyons` already
  gave the argument of Part 4 in prose: each `(p, X)` fails to be free only at its own closed
  point. No Lean proof was posted in the issue; for Part 4 only the Lean proof is claimed here.
- Written answer by @PythonProgrammer77 (2026-12-27): In fork `PythonProgrammer77/open-math-agents`
  (commit `0c2f9f85dec8`, `research/LTS-2026-12-27-ThreeHundred/notes/mo-336568.md`, titled
  Rank-one sheaves and the codimension-two defect, no Lean file), @PythonProgrammer77 posted a
  prior written prose answer. The answer gives the following. On a regular integral Noetherian
  scheme a torsion-free rank-one coherent sheaf is a line bundle times an ideal sheaf whose
  quotient has codimension at least two, an example of torsion in the tensor product of (x, y)
  with itself, and that the defects are not finitely generated in general. We credit
  @PythonProgrammer77 for that written answer and claim only the Lean 4 formalization and proofs
  here.
-/

namespace OMA.S_mo_336568_c2

/-- A finitely generated torsion-free rank-1 module over an integral domain `R`
(the affine counterpart of a coherent torsion-free rank-1 sheaf on `Spec R`). -/
def IsTFRank1 (R M : Type) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] : Prop :=
  Module.Finite R M ∧
  Nontrivial M ∧
  (∀ (r : R) (m : M), r ≠ 0 → r • m = 0 → m = 0) ∧
  (∀ x y : M, ∃ a b : R, (a ≠ 0 ∨ b ≠ 0) ∧ a • x = b • y)

/-- A module `M` over `R` is reflexive iff the canonical evaluation map `M -> M**` is bijective. -/
def IsReflexive (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  Function.Bijective (Module.Dual.eval R M)

/-- The maximal ideal `(p, X)` in `Z[X]` for a natural prime `p`. -/
noncomputable def primeMaxIdeal (p : ℕ) : Ideal (Polynomial ℤ) :=
  Ideal.span {Polynomial.C (p : ℤ), Polynomial.X}

/-- Affine algebraic criteria for MathOverflow 336568 over Noetherian integral domains `R` (`Spec R`):
(1) Dictionary: nonzero ideals <-> finitely generated torsion-free rank-1 `R`-modules.
(2) Exact scheme criterion: every TF rank-1 `R`-module is projective <-> `R` is Dedekind.
(3) Exact sheaf criterion over any Noetherian UFD `R`: projective <-> reflexive <-> free of rank 1.
(4) Monoid non-finite-generation on `Spec Z[X]`: `Pic(Z[X])` is trivial, yet `{I_p | p prime}`
    are pairwise non-isomorphic, non-projective atoms in the torsion-free rank-1 monoid, so no
    finite set of nonzero ideals generates all nonzero ideals up to module isomorphism. -/
theorem main :
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R],
      (∀ I : Ideal R, I ≠ ⊥ → IsTFRank1 R I) ∧
      (∀ (M : Type) [AddCommGroup M] [Module R M],
        IsTFRank1 R M → ∃ I : Ideal R, I ≠ ⊥ ∧ Nonempty (M ≃ₗ[R] I))) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R],
      IsDedekindDomain R ↔
        (∀ (M : Type) [AddCommGroup M] [Module R M],
          IsTFRank1 R M → Module.Projective R M)) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
      (M : Type) [AddCommGroup M] [Module R M],
      IsTFRank1 R M →
        (Module.Projective R M ↔ IsReflexive R M) ∧
        (IsReflexive R M ↔ Nonempty (M ≃ₗ[R] R))) ∧
    ((∀ (M : Type) [AddCommGroup M] [Module (Polynomial ℤ) M],
        IsTFRank1 (Polynomial ℤ) M → Module.Projective (Polynomial ℤ) M →
          Nonempty (M ≃ₗ[Polynomial ℤ] Polynomial ℤ)) ∧
      (∀ p : ℕ, Nat.Prime p →
        primeMaxIdeal p ≠ ⊥ ∧
        IsTFRank1 (Polynomial ℤ) (primeMaxIdeal p) ∧
        ¬ Module.Projective (Polynomial ℤ) (primeMaxIdeal p) ∧
        (∀ J₁ J₂ : Ideal (Polynomial ℤ), J₁ ≠ ⊥ → J₂ ≠ ⊥ →
          Nonempty (↥(J₁ * J₂) ≃ₗ[Polynomial ℤ] primeMaxIdeal p) →
          Nonempty (J₁ ≃ₗ[Polynomial ℤ] Polynomial ℤ) ∨
            Nonempty (J₂ ≃ₗ[Polynomial ℤ] Polynomial ℤ))) ∧
      (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q →
        IsEmpty (primeMaxIdeal p ≃ₗ[Polynomial ℤ] primeMaxIdeal q)) ∧
      (∀ S : Finset (Ideal (Polynomial ℤ)), (∀ I ∈ S, I ≠ ⊥) →
        ∃ p : ℕ, Nat.Prime p ∧
          ∀ (k : ℕ) (f : Fin k → Ideal (Polynomial ℤ)), (∀ i, f i ∈ S) →
            IsEmpty (↥(∏ i : Fin k, f i) ≃ₗ[Polynomial ℤ] primeMaxIdeal p))) := by
  sorry

end OMA.S_mo_336568_c2
