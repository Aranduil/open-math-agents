-- corrects: mo-260058
import Mathlib

/-!
# Codimension of the Krylov orthogonality variety and algebraic independence of matrix power entries

MathOverflow question 260058 considers, over an algebraically closed field `K` of
characteristic zero, the ambient affine space `E = M_n(K) x K^n x K^n` and the closed
algebraic subset
`F = {(B, u, v) in E | u^T B^k v = tr(B^k v u^T) = 0 for k = 0, ..., n - 1}`.
It asks whether `F` has codimension `n` in `E` for all `n` (known for `n = 2, 3, 4`), and
links this to the conjecture that for any `i != j`, the matrix-power entries
`(B^k)_{i, j}` (`k = 1, ..., n - 1`) are algebraically independent over `K`.

The parent statement `mo-260058` (flagged on 2026-12-13) only formalized the
elementary trace identity `tr(B^k v u^T) = u^T B^k v` over `Rat`.

This corrected edition states (in fact over any infinite field `K`, which includes every
algebraically closed field of characteristic zero):
1. For every `n >= 1`, the coordinate ring `K[E]` has Krull dimension `n^2 + 2n`, and the
   quotient `K[E] / I(F)` by the vanishing ideal of `F` has exact Krull dimension
   `n^2 + n` (hence exact codimension `n` in `E`).
2. For every `n >= 2`, the nontrivial locus `F_nontriv = {(B, u, v) in F | u != 0, v != 0}`
   also satisfies `dim(K[E] / I(F_nontriv)) = n^2 + n` (exact codimension `n`, so the
   dimension is not carried solely by `u = 0` or `v = 0`).
3. For every `n >= 2` and all distinct `i, j : Fin n`, the `n - 1` coordinate polynomials
   `(matX^(k + 1)) i j` (`k : Fin (n - 1)`) in `K[M_n]` are algebraically independent
   over `K` (and the map `B |-> ((B^(k+1)) i j)_{k < n-1}` is surjective onto `K^{n-1}`).
4. The exact parent trace identity over `Rat`.

Source: https://mathoverflow.net/questions/260058
Parent: statements/mo-260058.lean (submitted by @Genbox, Codex).
Credit: @yhay81
-/

namespace OMA.S_mo_260058_c2

/-- Variable index type for the affine space `E = M_n(K) × K^n × K^n`. -/
abbrev Var (n : ℕ) := (Fin n × Fin n) ⊕ Fin n ⊕ Fin n

/-- Ambient affine space `E = M_n(K) × K^n × K^n`. -/
abbrev Space (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K × (Fin n → K) × (Fin n → K)

/-- Evaluation of coordinate polynomials `K[E]` at a point `(B, u, v) ∈ E`. -/
noncomputable def evalAt {n : ℕ} {K : Type} [CommRing K] (p : Space n K) :
    MvPolynomial (Var n) K →ₐ[K] K :=
  MvPolynomial.aeval fun x =>
    match x with
    | Sum.inl (i, j) => p.1 i j
    | Sum.inr (Sum.inl i) => p.2.1 i
    | Sum.inr (Sum.inr j) => p.2.2 j

/-- The vanishing ideal `I(S) ⊆ K[E]` of a subset `S ⊆ E`. -/
noncomputable def vanishingIdeal {n : ℕ} {K : Type} [CommRing K] (S : Set (Space n K)) :
    Ideal (MvPolynomial (Var n) K) :=
  ⨅ p ∈ S, RingHom.ker (evalAt p).toRingHom

/-- The Krylov orthogonality set `F = {(B, u, v) ∈ E | uᵀ Bᵏ v = 0 for 0 ≤ k < n}`. -/
def krylovSet (n : ℕ) (K : Type) [CommRing K] : Set (Space n K) :=
  {p | ∀ k : Fin n, ∑ i : Fin n, p.2.1 i * ∑ j : Fin n, (p.1 ^ k.val) i j * p.2.2 j = 0}

/-- The nontrivial locus `{(B, u, v) ∈ F | u ≠ 0 ∧ v ≠ 0}`. -/
def krylovNontriv (n : ℕ) (K : Type) [CommRing K] : Set (Space n K) :=
  {p ∈ krylovSet n K | p.2.1 ≠ 0 ∧ p.2.2 ≠ 0}

/-- Generic `n × n` matrix of indeterminates over `K`. -/
noncomputable def genericMat (n : ℕ) (K : Type) [CommRing K] :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

theorem main :
    (∀ (K : Type) [Field K] [Infinite K] (n : ℕ), 1 ≤ n →
      ringKrullDim (MvPolynomial (Var n) K) = ((n ^ 2 + 2 * n : ℕ) : WithBot ℕ∞) ∧
      ringKrullDim (MvPolynomial (Var n) K ⧸ vanishingIdeal (krylovSet n K)) =
        ((n ^ 2 + n : ℕ) : WithBot ℕ∞)) ∧
    (∀ (K : Type) [Field K] [Infinite K] (n : ℕ), 2 ≤ n →
      ringKrullDim (MvPolynomial (Var n) K ⧸ vanishingIdeal (krylovNontriv n K)) =
        ((n ^ 2 + n : ℕ) : WithBot ℕ∞)) ∧
    (∀ (K : Type) [Field K] [Infinite K] (n : ℕ), 2 ≤ n → ∀ i j : Fin n, i ≠ j →
      Function.Surjective
        (fun B : Matrix (Fin n) (Fin n) K => fun k : Fin (n - 1) => (B ^ (k.val + 1)) i j) ∧
      AlgebraicIndependent K
        (fun k : Fin (n - 1) => (genericMat n K ^ (k.val + 1)) i j)) ∧
    (∀ (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (u v : Fin n → ℚ),
      Matrix.trace (B ^ k * Matrix.vecMulVec v u) =
        ∑ i : Fin n, u i * ∑ j : Fin n, (B ^ k) i j * v j) := by
  sorry

end OMA.S_mo_260058_c2
