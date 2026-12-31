-- corrects: mo-319337
import Mathlib

/-!
# Largest affine subspace of orthogonal matrices over F_2, in every dimension

Source: https://mathoverflow.net/questions/319337 (asked by DavitS on 2018-12-23).
Credit: @pankajarm

## The problem text on Left to Solve, word for word

> Determine the largest dimension $k$ of an affine subspace $W$ of $M_n(\mathbb F_2)$ that is contained in $O(n)$, as a function of $n$.
>
> **Definitions**
> - $M_n(\mathbb F_2)$ is the $\mathbb F_2$-vector space of $n\times n$ matrices over the field with two elements.
> - $O(n)=\{A\in M_n(\mathbb F_2):AA^T=I\}$ is the set of orthogonal matrices.
> - An affine subspace is a coset (translate) $A+U$ of a linear subspace $U\subseteq M_n(\mathbb F_2)$; its dimension is $\dim U=k$, so it has $2^k$ elements.
>
> **What counts as a solution**: the exact maximum $k$ for every $n$, with an affine subspace attaining it and a proof of the matching upper bound.

## The flag on the parent

The parent `mo-319337` is flagged in content/community_review.json (2026-12-30, issue 243863,
reporter CydeWeys, confirmed by eltociear and mickeyc17; jswiergo also confirmed in the issue).
Its reason, word for word:

> Community review (issue 243863): The formalization in statements/mo-319337.lean restricts a general-dimension problem to the single small case n = 4 and hardcodes the answer 3. Live inspection of https://mathoverflow.net/questions/319337 shows zero answers and confirms the question asks for all n: "Let M_n(F_2) be the vector space of all n x n matrices over the finite field F_2. Let O(n) subset M_n(F_2) be the set of all orthogonal matrices and W subseteq O(n) be an affine subspace (coset of a linear subspace) of dimension k. What is the largest possible value of k? That is I want to find the largest size of affine subspaces in O(n)." Lines 18–21 of statements/mo-319337.lean instead state `IsGreatest {k : ℕ | ∃ W : AffineSubspace (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)), ...} 3`, solving only a commenter remark about n = 4 while omitting general n. Statement: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-319337.lean Proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-319337.lean

This edition states every `n`.

## What is stated

For every `n ≥ 0` the largest dimension is `C(⌊n/2⌋ + 1, 2)`, the number of entries on and
above the diagonal of a symmetric `⌊n/2⌋ × ⌊n/2⌋` matrix. For `n = 0, 1, ..., 8` this is
`0, 0, 1, 1, 3, 3, 6, 6, 10`; `n = 4` gives the parent's value 3.

The set of dimensions is written as in the parent: `W` is a nonempty Mathlib `AffineSubspace` of
`Matrix (Fin n) (Fin n) (ZMod 2)`, every member `A` of `W` satisfies `A * Aᵀ = 1`, and the
dimension of `W` is the `finrank` over `ZMod 2` of its direction (the linear subspace `U` with
`W = A + U`). `IsGreatest` says both that some such `W` has dimension `C(⌊n/2⌋ + 1, 2)` and that
none has a larger one, which are the two things the problem text asks for.

## Credit and earlier work

* The MathOverflow page has no answer (read 2026-12-31). Its one comment, by user38495
  (2019-01-08), bounds `k` by `[n/2]^2` from the 2-part of `|O(n)|`, says this is attained for
  `n = 2, 3`, and finds only a 2-dimensional `W` for `n = 4`. The bound here is smaller than
  `[n/2]^2` from `n = 4` on, and its proof does not use that argument.
* The parent is t1c1's (pull requests 131749 and 131763, and batch pull request 171999, merged
  2026-12-02). It states the case `n = 4`, with largest dimension 3.
* The attaining subspaces are due to ckpxgfnksd-max, in a comment on issue 243863
  (2026-12-10): with `m = ⌊n/2⌋` and `P` the `n × m` matrix with columns `e₁ + e₂, e₃ + e₄, ...`,
  the matrices `I + P C Pᵀ` with `C` symmetric form an affine subspace of `O(n)` of dimension
  `C(m + 1, 2)`. That comment also notes that every orthogonal matrix fixes `(1, ..., 1)`,
  reduces the problem through that vector to affine subspaces of a symplectic group (for even `n`:
  `1 + max (dim 𝒜 + dim F(𝒜))` over affine `𝒜 ∋ I` in `Sp(W)`, `F(𝒜)` the common fixed space),
  gives the largest dimensions `0, 1, 1, 3, 3, 6` for `n = 1, ..., 6` (the last two with a
  computer search), and leaves the exact maximum for general `n` open.
* chalu72, issue 386294 (2026-12-27), proved in Lean (branch mo-319337-corrected of
  chalu72/open-math-agents, commit 0b05a8a785) that this construction attains `C(⌊n/2⌋ + 1, 2)`
  for every `n`, together with the case `n = 4`; that issue states only the lower bound and says
  the exact maximum is not known to its author.
* The attaining half of the proof here follows chalu72's Lean at that commit (Apache-2.0):
  `P`, `PtP`, `Psi`, `Psi_inj`, `orth_of` and `attain` follow `p451_P`, `p451_PtP`, `p451_L`,
  `p451_inj`, `p451_orth` and `p451_lower`, with the same matrix `P`, the same indexing of the
  symmetric matrices by `Sym2 (Fin m)`, the same linear map and the same closing steps of the
  final lemma. Changed here: `PᵀP = 0` by splitting off the two terms of each column instead of
  an involution, and injectivity from the entries at `(2i, 2j)` (`Psi_entry`) instead of a left
  inverse of `P`.
* Public Lean also has the fixed vector: `Matrix.orthogonalGroup_zmodTwo_mulVec_ones` and
  `Matrix.mulVec_ones_of_mem_orthogonalGroup_zmodTwo` in
  PaperLib/LinearAlgebra/Matrix/OrthogonalF2.lean (google-deepmind/formal-papers, commit
  829bf655c5) say that every orthogonal matrix over `F₂` fixes `(1, ..., 1)`. The proof here uses
  the same fact for any nondegenerate symmetric form (`kills_z`).
* So the attainment half of `IsGreatest` is earlier work, credited above. What this edition adds
  is the matching upper bound for every `n`, which no source found states. Its proof starts from
  the same fixed vector `(1, ..., 1)` as ckpxgfnksd-max's comment and splits off the line or plane through
  it, but bounds the rest by the codimension of a common fixed subspace instead of the symplectic
  formula. The upper bound and its proof were found with Codex.

## How it is settled

Multiplying by `Aᵀ` for one member `A` moves `W` to `I + L` for a linear space `L` of matrices
with `dim L = k`, each `I + X` preserving the dot product `B` on `F₂ⁿ`. Since `B(v, v) = B(z, v)`
for `z = (1, ..., 1)`, every `I + X` fixes `z`. One shows `dim L ≤ C(⌊d/2⌋ + 1, 2)` for every
nondegenerate symmetric form of dimension `d`, by induction on `d`. If `B(z, z) = 1`, the line of
`z` splits off. Otherwise `d = 2m` is even, and there is a vector `e ≠ 0` such that the maps
`X ∈ L` with `X e = 0` all fix a nondegenerate plane. Then `dim L = dim (L e) + dim {X : X e = 0}`.
If `dim (L e) ≤ m`, the induction on the complement of the plane gives at most
`m + C(m, 2) = C(m + 1, 2)`. If `dim (L e) > m`, the maps with `X e = 0` kill `L e + F₂ e`, and a
bound by the codimension of a commonly fixed subspace gives at most `C(m + 1, 2)` again.
-/

namespace OMA.S_mo_319337_c2

theorem main : ∀ n : ℕ,
    IsGreatest {k : ℕ | ∃ W : AffineSubspace (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      (W : Set (Matrix (Fin n) (Fin n) (ZMod 2))).Nonempty ∧
      (∀ A ∈ W, A * A.transpose = 1) ∧ Module.finrank (ZMod 2) W.direction = k}
      ((n / 2 + 1).choose 2) := by
  sorry

end OMA.S_mo_319337_c2
