-- corrects: mo-479068
import Mathlib

/-!
# Maximal uniserial modules and finiteness of uniserial modules in commutative local algebras

Source: https://mathoverflow.net/questions/479068

Let `A` be a finite-dimensional commutative local `K`-algebra with residue field `K`
(`Module.finrank K (A / m) = 1`, where `m = IsLocalRing.maximalIdeal A`). A module `M` over `A`
is uniserial if its lattice of `A`-submodules is totally ordered:
`∀ P Q : Submodule A M, P ≤ Q ∨ Q ≤ P`.

The MathOverflow post takes a finite-dimensional `K`-algebra `A`, which it allows to be assumed
local and commutative. The residue field `K` (`dim_K (A / m) = 1`) is an extra assumption of this
edition, not of the source (it holds for instance when `K` is algebraically closed). The post asks:
- Question 1: What is the maximal `K`-vector space dimension of a uniserial `A`-module? Is there a
  good bound or a way to construct a maximal uniserial module? In particular, for
  `A = K[x, y] / (x^n, y^n)`, is `K[x] / (x^n)` (of dimension `n`) a maximal uniserial `A`-module?
- Question 2: Which algebras have only finitely many (isomorphism classes of) uniserial modules?
  The post notes that this is stated as an open problem in the 1994 book of Auslander, Reiten
  and Smalø (Representation Theory of Artin Algebras); for general algebras it stays open and is
  not settled here.

Parent statement `mo-479068` (batch PR #176465 by @AndrewG179, 2026-12-02; review issue #190559
by @tomo3141592653 on 2026-12-04, confirmed by @jswiergo, @CydeWeys, and @RicoMinovo; recorded in
`content/community_review.json`) proved only the trivial cyclic bound `dim_K M <= dim_K A` (which
gives `n^2` rather than `n` on `K[x, y] / (x^n, y^n)`), omitting any sharp bound, construction,
the `K[x, y] / (x^n, y^n)` example, and Question 2.

This corrected edition proves the following results on Question 1, and answers Question 2 only
for commutative local algebras with residue field `K` over an infinite field `K`:
1. Exact characterization of realizable uniserial dimensions (Question 1): for every
   finite-dimensional commutative local `K`-algebra `A` with `dim_K (A / m) = 1` and every `d >= 1`,
   there exists a uniserial `A`-module `M` of `K`-dimension `d` (equivalently an ideal `I` with
   `A / I` uniserial of dimension `d`) if and only if there exists a surjective `K`-algebra
   homomorphism `A -> K[X] / (X^d)`. Moreover, every uniserial `A`-module `M` (not assumed finite)
   is finite-dimensional over `K`, and if `d = dim_K M >= 1` then `A` surjects onto `K[X] / (X^d)`.
2. Sharp generating-set nilpotency bound (Question 1): if `S` is any finite generating set of `m`
   and `N >= 1` satisfies `g^N = 0` for all `g in S`, then every uniserial `A`-module `M` satisfies
   `dim_K M <= N` (because total ordering of submodules forces `m M = A (g v)` for a single
   generator `g in S`).
3. Exact answer for the asker's example `A = K[x, y] / (x^n, y^n)` for every `n >= 1` and every
   field `K`: `dim_K A = n^2`, every uniserial `A`-module has `dim_K M <= n`, and there exists a
   uniserial `A`-module of `K`-dimension exactly `n` (realized by `K[x] / (x^n)`).
4. Question 2 in the commutative local case with residue field `K`:
   `A` itself is uniserial if and only if `dim_K (A / m^2) <= 2` (i.e., `dim_K (m / m^2) <= 1`);
   and whenever `K` is infinite, `A` has only finitely many ideals `I` with `A / I` uniserial
   (equivalently finitely many isomorphism classes of uniserial `A`-modules, since isomorphic
   cyclic `A`-modules over a commutative ring have equal annihilator ideals) if and only if `A` is
   uniserial (equivalently `dim_K (A / m^2) <= 2`).

Earlier work: On MathOverflow, https://mathoverflow.net/questions/479068 (Mare, 2024-09-17) has 0
answers and 0 comments. In `open-math-agents`, parent `statements/mo-479068.lean` and its proof
landed in batch PR #176465 (@AndrewG179, 2026-12-02), with shorter-proof PRs #190879
(@jacksundaynature), #279651 (@A9banian), and open #241091 (@gabriellignelli) targeting the same
cyclic bound `dim M <= dim A`; review issue #190559 (@tomo3141592653, 2026-12-04; confirmed by
@jswiergo, @CydeWeys, and @RicoMinovo, with @RicoMinovo checking the `n = 2` case of
`K[x,y]/(x^2,y^2)` in prose) flagged the parent without posting any Lean proof. Not in #387659;
no upstream issue, comment, or PR has proved any of Parts 1 to 4 in Lean.

PythonProgrammer77 (with Codex) posted a written answer to this question on 2026-12-27
(github.com/PythonProgrammer77/open-math-agents/blob/c20d5dcfb427/research/LTS-2026-12-27-ThreeHundred/notes/mo-479068.md).
The answer gives the following. The maximal length of a uniserial module over K[x,y]/(x^n, y^n) is
n, attained by killing y, and over an infinite field there are infinitely many nonisomorphic ones.
It has no Lean proof; this edition claims only its Lean proof.
-/

namespace OMA.S_mo_479068_c2

/-- A module `M` over `A` is uniserial if its submodules are totally ordered by inclusion. -/
def IsUniserial (A M : Type*) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  ∀ P Q : Submodule A M, P ≤ Q ∨ Q ≤ P

/-- The truncated bivariate polynomial algebra `K[x, y] / (x^n, y^n)`. -/
abbrev truncBivar (K : Type*) [Field K] (n : ℕ) : Type _ :=
  MvPolynomial (Fin 2) K ⧸
    Ideal.span ({MvPolynomial.X (0 : Fin 2) ^ n, MvPolynomial.X (1 : Fin 2) ^ n} :
      Set (MvPolynomial (Fin 2) K))

/-- The truncated univariate polynomial algebra `K[X] / (X^d)`. -/
abbrev truncUniv (K : Type*) [Field K] (d : ℕ) : Type _ :=
  Polynomial K ⧸ Ideal.span ({Polynomial.X ^ d} : Set (Polynomial K))

theorem main :
    (∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] [IsLocalRing A],
      Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1 →
      (∀ (M : Type) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M],
        IsUniserial A M →
        Module.Finite K M ∧
        (1 ≤ Module.finrank K M →
          ∃ φ : A →ₐ[K] truncUniv K (Module.finrank K M), Function.Surjective φ)) ∧
      (∀ d : ℕ, 1 ≤ d →
        ((∃ I : Ideal A, IsUniserial A (A ⧸ I) ∧ Module.finrank K (A ⧸ I) = d) ↔
          ∃ φ : A →ₐ[K] truncUniv K d, Function.Surjective φ))) ∧
    (∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] [IsLocalRing A]
      (S : Finset A) (N : ℕ),
      Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1 →
      Ideal.span (S : Set A) = IsLocalRing.maximalIdeal A →
      1 ≤ N →
      (∀ g ∈ S, g ^ N = 0) →
      ∀ (M : Type) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M],
        IsUniserial A M →
        Module.Finite K M ∧ Module.finrank K M ≤ N) ∧
    (∀ (K : Type) [Field K] (n : ℕ), 1 ≤ n →
      Module.finrank K (truncBivar K n) = n ^ 2 ∧
      (∀ (M : Type) [AddCommGroup M] [Module K M] [Module (truncBivar K n) M]
        [IsScalarTower K (truncBivar K n) M],
        IsUniserial (truncBivar K n) M →
        Module.Finite K M ∧ Module.finrank K M ≤ n) ∧
      (∃ I : Ideal (truncBivar K n),
        IsUniserial (truncBivar K n) (truncBivar K n ⧸ I) ∧
        Module.finrank K (truncBivar K n ⧸ I) = n)) ∧
    (∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] [IsLocalRing A],
      Module.finrank K (A ⧸ IsLocalRing.maximalIdeal A) = 1 →
      (IsUniserial A A ↔ Module.finrank K (A ⧸ (IsLocalRing.maximalIdeal A ^ 2)) ≤ 2) ∧
      (Infinite K →
        ({I : Ideal A | IsUniserial A (A ⧸ I)}.Finite ↔ IsUniserial A A))) := by
  sorry

end OMA.S_mo_479068_c2
