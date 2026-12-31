-- corrects: mo-287724
import Mathlib

/-!
# Deriving the d-fold finite free convolution identity from the pairwise identity

Source: https://mathoverflow.net/questions/287724
Credit: @yhay81

The question asks how to derive the d-fold identity
`E_{P_1,...,P_d ~ S_n} [chi_x(P_1 M P_1^T + ... + P_d M P_d^T)] = (x - d) * p^{⊞ d}(x)`
from the pairwise identity
`E_{P ~ S_n} [chi_x(A + P B P^T)] = (x - (a + b)) * (p_1 ⊞ p_2)(x)`
for symmetric `n x n` real matrices `A, B` with constant row sums `a, b` and
`chi_x(A) = (x - a) p_1(x)`, `chi_x(B) = (x - b) p_2(x)`.

What changed: in a comment asking whether `M` should also have constant row sums, the questioner
replied that one may assume `M` has constant row sum `1`. The original edition omitted both this
constant-row-sum hypothesis on `M` and the pairwise identity given in the question. This corrected
edition adds `∀ i, ∑ j, M i j = 1` and takes the pairwise identity as an explicit hypothesis,
reusing `boxplus`, `permConjugate`, and `expectedCharpoly` unchanged from `mo-287724`.

Conventions:
* `boxplus m p q` is the differential formula for the degree-`m` finite free additive convolution
  `∑_{k=0}^m (q.coeff (m - k) * (m - k)! / m!) • p^{(k)}`, matching the formula referenced in the
  questioner's comment and the answer on MathOverflow #287724.
* `permConjugate σ M = M.submatrix σ.symm σ.symm` equals `P_σ M P_σ^T` for the permutation matrix
  sending the `i`-th basis vector to the `σ(i)`-th basis vector.
* The conclusion iterates `q ↦ boxplus (n - 1) q p` starting from `p`, `d - 1` times, which is the
  `d`-fold convolution `p^{⊞ d}`.

Not covered: proving the pairwise identity itself, which the question takes as given.
-/

namespace OMA.S_mo_287724_c2

open Polynomial
open scoped BigOperators

/-- The degree-`m` finite free additive convolution, in its differential formula. -/
noncomputable def boxplus (m : ℕ) (p q : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1),
    (q.coeff (m - k) * ((m - k).factorial : ℝ) / (m.factorial : ℝ)) •
      (Polynomial.derivative^[k]) p

/-- Conjugation by the permutation matrix that sends the i-th basis vector to
the σ(i)-th basis vector. -/
def permConjugate {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  M.submatrix σ.symm σ.symm

/-- Average over all ordered tuples of independent uniform permutations. -/
noncomputable def expectedCharpoly {n : ℕ} (d : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ℝ[X] :=
  (Fintype.card (Fin d → Equiv.Perm (Fin n)) : ℝ)⁻¹ •
    ∑ σ : Fin d → Equiv.Perm (Fin n), (∑ i, permConjugate (σ i) M).charpoly

/-- Deriving the `d`-fold identity from the pairwise identity when `M` is symmetric with
constant row sum `1`. -/
theorem main :
    ∀ (n : ℕ), 0 < n → Even n →
    (∀ (A B : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) (p₁ p₂ : ℝ[X]),
      A.IsSymm → B.IsSymm →
      (∀ i : Fin n, ∑ j : Fin n, A i j = a) →
      (∀ i : Fin n, ∑ j : Fin n, B i j = b) →
      A.charpoly = (X - C a) * p₁ →
      B.charpoly = (X - C b) * p₂ →
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin n), (A + permConjugate σ B).charpoly =
          (X - C (a + b)) * boxplus (n - 1) p₁ p₂) →
    ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm →
      (∀ i : Fin n, ∑ j : Fin n, M i j = 1) →
      M.charpoly = (X - 1) ^ (n / 2) * (X + 1) ^ (n / 2) →
    ∀ (p : ℝ[X]), M.charpoly = (X - 1) * p →
    ∀ (d : ℕ), 0 < d →
      expectedCharpoly d M =
        (X - C (d : ℝ)) * (fun q => boxplus (n - 1) q p)^[d - 1] p := by sorry

end OMA.S_mo_287724_c2
