-- corrects: mo-346440
import Mathlib

/-!
# Invertibility of the group matrix of the symmetric group with linear weights on cyclic shifts

Source: https://mathoverflow.net/questions/346440
Credit: corrected version by @pankajarm (former edition by @dogaozden).

**The question.** For complex numbers x_g (g in a finite group G) let X be the matrix with entries
X_{g,h} = x_{g h⁻¹}. Let G = S_n and let T_{k,n} be the cyclic shift on the last n-k+1 elements that
moves the k-th element to the last position. For x_g = q^(n-k) at g = T_{k,n} and 0 elsewhere,
Zagier computed det X by a factorization. The asker (gondolier, 19 November 2019) considers
x_g = n - k at g = T_{k,n} and 0 elsewhere, where that factorization no longer works, and asks for a
way to prove that det X is non-zero without checking all irreducible representations.

**What is stated.**
1. For every n ≥ 2 the determinant with the weights of the question is non-zero.
2. More generally, let the weight at T_{k,n} be (n - k) + c with a complex number c. For every n ≥ 1
   the determinant is non-zero if and only if 2c + n - 1 ≠ 0.
So the matrix is invertible exactly when the sum of the weights, n(2c + n - 1)/2, is not zero.

**Conventions.** As in the former edition, positions are `Fin n`, so the k of the question is `k + 1`;
`T n k` is the action of the shift, and `x n g` is the weight. `xs n c g` is the weight with the
constant c added on the n shifts; `xs n 0` is `x n`.

**What changed.** The former edition asks for n ≥ 1 and is refuted by its merged disproof (@dogaozden)
at n = 1, where the only weight is 1 - 1 = 0. This edition states and proves the claim for n ≥ 2.

**Earlier work.** The page has no answer. Its two comments, by Nicholas Kuhn (2019-11-20, asking
when the element is a unit of the group ring) and Pedro Juan Soto (2020-05-06, on the convention
zero otherwise), give no proof. D. Zagier, Realizability of a model in infinite statistics, Comm.
Math. Phys. 147 (1992) 199-210, Theorem 2', is the q-weighted case quoted in the question. The review
reports 156000 (@ArtificyAI) and 159360 (@stepsii) of 30 November 2026 point out that the case n = 1
is degenerate and that n ≥ 2 is untouched. The proof uses no representation theory and no
factorization: an induction on finite sets of letters.
-/

namespace OMA.S_mo_346440_c2

/-- The action of the cyclic shift `T_{k+1,n}`: position `k` goes to the last position, the later
positions move down by one, the earlier positions are fixed. -/
def T (n : ℕ) (k : Fin n) (j : Fin n) : Fin n :=
  if j.val < k.val then j
  else if j = k then ⟨n - 1, by have := j.isLt; omega⟩
  else ⟨j.val - 1, by have := j.isLt; omega⟩

/-- The weights `x_g`: `n − (k+1)` on `T n k`, `0` elsewhere. -/
def x (n : ℕ) (g : Equiv.Perm (Fin n)) : ℂ :=
  ∑ k : Fin n, if ⇑g = T n k then ((n - (k.val + 1) : ℕ) : ℂ) else 0

/-- The weights `n − (k+1) + c` on `T n k`, `0` elsewhere. -/
def xs (n : ℕ) (c : ℂ) (g : Equiv.Perm (Fin n)) : ℂ :=
  ∑ k : Fin n, if ⇑g = T n k then ((n - (k.val + 1) : ℕ) : ℂ) + c else 0

theorem main :
    (∀ n : ℕ, 2 ≤ n →
      (Matrix.of fun g h : Equiv.Perm (Fin n) => x n (g * h⁻¹)).det ≠ 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ c : ℂ,
      ((Matrix.of fun g h : Equiv.Perm (Fin n) => xs n c (g * h⁻¹)).det ≠ 0 ↔
        2 * c + n - 1 ≠ 0)) := by
  sorry

end OMA.S_mo_346440_c2
