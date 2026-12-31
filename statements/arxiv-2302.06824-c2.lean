-- corrects: arxiv-2302.06824
import Mathlib

/-!
# The total least squares solution with row and column constraints is strongly consistent (Aishima)

Source: https://arxiv.org/abs/2302.06824 (Kensuke Aishima, Consistent estimation with the use of
orthogonal projections for a linear regression model with errors in the variables), Theorem 5 and
Section 3.

The problem asks: a regression model with errors in the variables leads to a constrained total least
squares problem with row and column constraints, and "although this problem can be numerically solved,
it is unknown whether the solution has consistency in the statistical sense". The paper answers yes
(Theorem 5: the solution converges to the true parameter with probability one), and this edition
states that answer.

Earlier work. The theorem is that of the paper; the cases without row constraints or without column
constraints are due to Gleser, to Van Huffel and Zha, and to Aishima (JSIAM Letters 14, 2022). Only
this Lean statement and its proof are claimed here. The parent statement arxiv-2302.06824 states only
the first half of Lemma 2, a rank identity, and the review of the parent (issue 277319, @CydeWeys) notes
that it omits the consistency problem.

The model, equations (13) to (16) of the paper. The true matrices satisfy Ā X = B̄, with n = k + p columns
in Ā and l columns in B̄. The first j rows of A and B and the first k columns of A are observed without
error; every other entry is observed with noise:
  A = [A₁₁ A₁₂; A₂₁ Ā₂₂ + E_A], B = [B₁; B̄₂ + E_B].
The rows of [E_A E_B] are independent and identically distributed with mean 0 and covariance σ² I
(Assumption 1), and [A₁₁ A₁₂] has rank j (equation (16)). The number of noisy rows is called m here
(it is m - j in the paper, which has the same asymptotics since j is fixed).

The constrained total least squares problem, equation (10) of the paper: minimize ‖ΔA‖² + ‖ΔB‖² (Frobenius
norms) over X, ΔA, ΔB with
  [A₁₁ A₁₂; A₂₁ A₂₂ + ΔA] X = [B₁; B₂ + ΔB].
`IsCTLS` says that X is the solution vector of a minimizer.

The assumption on the design (`Design`). The columns of P form an orthonormal basis of the null space of
[A₁₁ A₁₂ B₁]; with C̄₂ = [A₂₁ Ā₂₂ B̄₂] the limit T of m⁻¹ Pᵀ C̄₂ᵀ C̄₂ P exists and has rank n - j. This is
Assumption 3 of the paper, now with columns observed without error. It is weaker than each of the two
assumptions the paper uses with column constraints. Assumption 4 asks for the limit S̄ of m⁻¹ C̄₂ᵀ C̄₂ itself,
for rank(Pᵀ S̄ P) = n - j, and for a positive definite limit of m⁻¹ A₂₁ᵀ A₂₁, which is not needed.
Assumption 5 is stated after a reduction to A₁₁ = 0; there P consists of the first k unit vectors and of
the paper's P̃, so the three limits it provides are the blocks of T, and T has rank k + (n - j - k) by the Schur
complement of the positive definite block. No reduction to A₁₁ = 0 is made here.

What is stated (`main`). With probability one:
* for all large m the constrained problem has a solution, and
* every sequence that consists, for large m, of solutions converges to the true X.
So the result does not depend on how a solution is chosen when there are several. The first point is not in
the paper, which speaks only of "the solution vector". The case j = n is allowed here, while the paper has
j < n.

Not stated: the consistency of the second estimator of the paper (Theorem 4), which is not the solution of
the constrained total least squares problem.
-/

namespace OMA.S_arxiv_2302_06824_c2

open Matrix MeasureTheory ProbabilityTheory Filter Topology

/-- The constraint of (10): the first `j` rows and the first `k` columns are not perturbed. -/
def Feasible {j k p l m : ℕ} (A₁₁ : Matrix (Fin j) (Fin k) ℝ) (A₁₂ : Matrix (Fin j) (Fin p) ℝ)
    (B₁ : Matrix (Fin j) (Fin l) ℝ) (A₂₁ : Matrix (Fin m) (Fin k) ℝ) (A₂₂ : Matrix (Fin m) (Fin p) ℝ)
    (B₂ : Matrix (Fin m) (Fin l) ℝ) (X : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ)
    (dA : Matrix (Fin m) (Fin p) ℝ) (dB : Matrix (Fin m) (Fin l) ℝ) : Prop :=
  fromBlocks A₁₁ A₁₂ A₂₁ (A₂₂ + dA) * X = fromRows B₁ (B₂ + dB)

/-- The squared Frobenius norm of the perturbation. -/
def cost {p l m : ℕ} (dA : Matrix (Fin m) (Fin p) ℝ) (dB : Matrix (Fin m) (Fin l) ℝ) : ℝ :=
  (∑ i, ∑ a, dA i a ^ 2) + (∑ i, ∑ b, dB i b ^ 2)

/-- `X` is a solution of the constrained total least squares problem (10). -/
def IsCTLS {j k p l m : ℕ} (A₁₁ : Matrix (Fin j) (Fin k) ℝ) (A₁₂ : Matrix (Fin j) (Fin p) ℝ)
    (B₁ : Matrix (Fin j) (Fin l) ℝ) (A₂₁ : Matrix (Fin m) (Fin k) ℝ) (A₂₂ : Matrix (Fin m) (Fin p) ℝ)
    (B₂ : Matrix (Fin m) (Fin l) ℝ) (X : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ) : Prop :=
  ∃ dA dB, Feasible A₁₁ A₁₂ B₁ A₂₁ A₂₂ B₂ X dA dB ∧
    ∀ X' dA' dB', Feasible A₁₁ A₁₂ B₁ A₂₁ A₂₂ B₂ X' dA' dB' → cost dA dB ≤ cost dA' dB'

/-- The regression model with errors in the variables. -/
structure Model {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (j k p l : ℕ) where
  /-- the true parameter -/
  X : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ
  /-- the first `j` rows of `A` -/
  A₁₁ : Matrix (Fin j) (Fin k) ℝ
  /-- the first `j` rows of `A`, remaining columns -/
  A₁₂ : Matrix (Fin j) (Fin p) ℝ
  /-- row `i` of `A₂₁` -/
  a₂₁ : ℕ → Fin k → ℝ
  /-- row `i` of the true `Ā₂₂` -/
  a₂₂ : ℕ → Fin p → ℝ
  /-- the noise in row `i` of `[A₂₂ B₂]` -/
  E : ℕ → Ω → Fin p ⊕ Fin l → ℝ
  /-- the standard deviation of the noise -/
  σ : ℝ
  rank_eq : (fromCols A₁₁ A₁₂).rank = j
  indep : iIndepFun E μ
  ident : ∀ i, IdentDistrib (E i) (E 0) μ μ
  square_int : ∀ a, MemLp (fun ω => E 0 ω a) 2 μ
  mean_zero : ∀ a, ∫ ω, E 0 ω a ∂μ = 0
  cov : ∀ a b, ∫ ω, E 0 ω a * E 0 ω b ∂μ = if a = b then σ ^ 2 else 0

namespace Model

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {j k p l : ℕ} (M : Model μ j k p l)

/-- `B₁ = [A₁₁ A₁₂] X`. -/
def B₁ : Matrix (Fin j) (Fin l) ℝ := fromCols M.A₁₁ M.A₁₂ * M.X

/-- The first `m` rows of `A₂₁`. -/
def A₂₁ (m : ℕ) : Matrix (Fin m) (Fin k) ℝ := of fun i => M.a₂₁ i

/-- The first `m` rows of the true `Ā₂₂`. -/
def trueA₂₂ (m : ℕ) : Matrix (Fin m) (Fin p) ℝ := of fun i => M.a₂₂ i

/-- The first `m` rows of the true `B̄₂ = [A₂₁ Ā₂₂] X`. -/
def trueB₂ (m : ℕ) : Matrix (Fin m) (Fin l) ℝ := fromCols (M.A₂₁ m) (M.trueA₂₂ m) * M.X

/-- The observed `A₂₂ = Ā₂₂ + E_A`. -/
def obsA₂₂ (m : ℕ) (ω : Ω) : Matrix (Fin m) (Fin p) ℝ :=
  M.trueA₂₂ m + of fun (i : Fin m) a => M.E i ω (Sum.inl a)

/-- The observed `B₂ = B̄₂ + E_B`. -/
def obsB₂ (m : ℕ) (ω : Ω) : Matrix (Fin m) (Fin l) ℝ :=
  M.trueB₂ m + of fun (i : Fin m) b => M.E i ω (Sum.inr b)

/-- `[A₁₁ A₁₂ B₁]`. -/
def upper : Matrix (Fin j) ((Fin k ⊕ Fin p) ⊕ Fin l) ℝ := fromCols (fromCols M.A₁₁ M.A₁₂) M.B₁

/-- `C̄₂ = [A₂₁ Ā₂₂ B̄₂]`, first `m` rows. -/
def lower (m : ℕ) : Matrix (Fin m) ((Fin k ⊕ Fin p) ⊕ Fin l) ℝ :=
  fromCols (fromCols (M.A₂₁ m) (M.trueA₂₂ m)) (M.trueB₂ m)

/-- The assumption on the design: on the null space of `[A₁₁ A₁₂ B₁]`, with orthonormal basis `P`, the
matrix `m⁻¹ C̄₂ᵀ C̄₂` has a limit, and the limit has rank `n - j`. -/
def Design : Prop :=
  ∃ (q : ℕ) (P : Matrix ((Fin k ⊕ Fin p) ⊕ Fin l) (Fin q) ℝ) (T : Matrix (Fin q) (Fin q) ℝ),
    q + j = k + p + l ∧ Pᵀ * P = 1 ∧ M.upper * P = 0 ∧
    Tendsto (fun m : ℕ => (m : ℝ)⁻¹ • (Pᵀ * (M.lower m)ᵀ * M.lower m * P)) atTop (𝓝 T) ∧
    T.rank + j = k + p

/-- `X'` solves the constrained total least squares problem for the first `m` noisy rows. -/
def Solution (m : ℕ) (ω : Ω) (X' : Matrix (Fin k ⊕ Fin p) (Fin l) ℝ) : Prop :=
  IsCTLS M.A₁₁ M.A₁₂ M.B₁ (M.A₂₁ m) (M.obsA₂₂ m ω) (M.obsB₂ m ω) X'

end Model

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (j k p l : ℕ) (M : Model μ j k p l), M.Design →
    ∀ᵐ ω ∂μ, (∀ᶠ m in atTop, ∃ X', M.Solution m ω X') ∧
      ∀ X' : ℕ → Matrix (Fin k ⊕ Fin p) (Fin l) ℝ, (∀ᶠ m in atTop, M.Solution m ω (X' m)) →
        Tendsto X' atTop (𝓝 M.X) := by
  sorry

end OMA.S_arxiv_2302_06824_c2
