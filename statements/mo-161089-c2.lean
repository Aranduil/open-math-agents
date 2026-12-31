-- corrects: mo-161089
import Mathlib

/-!
# When the balance equation of a 3 x 3 matrix has exactly one non-trivial solution

Source: https://mathoverflow.net/questions/161089
Credit: corrected version by @pankajarm (former edition by @dogaozden).

**The question.** Martin Buber (22 March 2014): let A be a 3 x 3 matrix with zero diagonal and
entries a(i,j) ≥ 0, not assumed stochastic, and B the matrix with zero diagonal and all other
entries 1. The system to solve is ⟨π, πB⟩ = πA for a vector π with non-negative entries, where
⟨ , ⟩ is the entrywise product. The asker found by programming that the sequence πA / πB
(entrywise) converges to a solution and asks for a proof of existence and uniqueness of a solution,
except the trivial one.

**What is stated.** For every such A:
1. there is exactly one non-trivial solution if and only if no row of A is zero;
2. two solutions with all entries positive are equal, whatever A is;
3. if no row of A is zero, the solution has all entries positive if and only if no column of A
   is zero.
In particular, if all entries of A off the diagonal are positive there is exactly one non-trivial
solution, and it is positive.

**Reading choices.** The asker confirms in a comment that only non-negative solutions are meant;
so a solution is a vector with entries ≥ 0, and non-trivial means different from 0. The question
wishes for a proof through the convergence of the sequence. That convergence is not stated here;
existence and uniqueness are proved directly.

**What changed.** The former edition treats only matrices with the single non-zero entry a(1,2),
for which rows 2 and 3 are zero and the solution is not unique. The question asks for general A.

**Earlier work.** The page has no answer. In a comment of 22 March 2014 Federico Poloni names two
papers on a similar problem and suggests a change of variable: F. Poloni, Quadratic vector equations,
Linear Algebra Appl. 438 (2013) 1627-1644, and B. Meini and F. Poloni, A Perron iteration for the
solution of a quadratic vector equation arising in Markovian binary trees, SIAM J. Matrix Anal. Appl.
32 (2011) 248-261. They treat equations M x = a + b(x, x) with non-negative a and b, M an M-matrix,
and their minimal non-negative solution; no theorem covering the system above was found in them.
For positive entries off the diagonal the result is not new. Two comments on issue 235670 have it on
paper: @Cameron-Lyons (28 December 2026) proves existence by Brouwer's theorem and uniqueness of a
positive solution, and @Sinity (29 December 2026, commit 4694fc0240ae) proves existence, uniqueness
and local convergence, and gives a 4 x 4 example with three positive solutions. What is added here
is the Lean proof and the case of zero entries.
Pull request 148911 by @bufoproover (2026-11-30) states the question for general A together with the
convergence of the sequence, without proof; that statement fails for example at A = 0. The review
report 235670 by @CydeWeys (December 2026) points out that the former edition replaces the general
matrix by a degenerate one.
-/

namespace OMA.S_mo_161089_c2

open Matrix

/-- The matrix with zero diagonal and all other entries 1. -/
def B : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- A non-trivial solution of ⟨π, πB⟩ = πA with non-negative entries. -/
def IsSolution (A : Matrix (Fin 3) (Fin 3) ℝ) (π : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ π ≠ 0 ∧ ∀ i, π i * (π ᵥ* B) i = (π ᵥ* A) i

theorem main : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, (∀ i, A i i = 0) → (∀ i j, 0 ≤ A i j) →
    ((∃! π : Fin 3 → ℝ, IsSolution A π) ↔ ∀ i, ∃ j, A i j ≠ 0) ∧
    (∀ π ρ : Fin 3 → ℝ, IsSolution A π → IsSolution A ρ → (∀ i, 0 < π i) → (∀ i, 0 < ρ i) →
      π = ρ) ∧
    ((∀ i, ∃ j, A i j ≠ 0) → ∀ π : Fin 3 → ℝ, IsSolution A π →
      ((∀ i, 0 < π i) ↔ ∀ j, ∃ i, A i j ≠ 0)) := by
  sorry

end OMA.S_mo_161089_c2
