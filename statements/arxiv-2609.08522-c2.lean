-- corrects: arxiv-2609.08522
import Mathlib

/-!
# A linearly convergent Frank-Wolfe method whose update rank never exceeds the optimal rank (Qi, Wang, Zhang)

Source: https://arxiv.org/abs/2609.08522 (Houduo Qi, Haoning Wang and Liping Zhang, Rank-Adaptive
and Linearly Convergent Frank-Wolfe Method over Spectrahedron via Nonconvex Oracle), Lemmas 3.3(4),
3.7 and 4.1, Theorems 4.3, 4.4 and 4.6.

The problem asks: for convex optimization over the spectrahedron, is there a block-update
Frank-Wolfe method that converges linearly while its update rank never exceeds the unknown optimal
rank r* at any iteration? What counts as a solution is "an algorithm with r_t ≤ r* for all t and a
proof of linear convergence, possibly after a finite burn-in, under standard assumptions such as
quadratic growth and strict complementarity". The paper answers yes, and this edition states that
answer.

Earlier work. The algorithms and theorems are those of the paper; only this Lean statement and its
proof are claimed here. The parent statement arxiv-2609.08522 (by @ceejcake) covers Lemma 2.5 on
simplex balls and Example 3.2 and says that the convergence theory is not stated; the review of the
parent (issue 180844, @crapimge) notes the same.

The method. For the current iterate X with level d, the efficient rank k is computed from the
largest eigenvalues of X only. The oracle point is V (Λ_k - d) Vᵀ plus the missing trace on the first
column of V, where V holds eigenvectors of the gradient for its smallest eigenvalues. It gives a
lower bound b for the optimal value and the next level d = √(2 (f(X) - b) / μ). Algorithm 1 (`Erso`)
steps towards the oracle point. Algorithm 2 (`Corrective`) minimizes f over all segments from X to
the spectral set of the rank used. Every run of these rules is covered, for any choice of the
eigenvectors.

What is stated.
* `Oracle`: the oracle point for the thresholding rank minimizes the linear function over the
  spectrahedron intersected with the nonconvex spectral ball, the ball contains every point of the
  spectrahedron at Frobenius distance at most d, and the efficient rank does at least as well.
* `Runs`: both algorithms can be run from every starting point.
* `Adaptive`: the rate 4 L / (t + 1), the ranks never exceed r*, and they equal r* after an explicit
  number of steps.
* `Linear`: the linear rate of Algorithm 2 with explicit constants.
* `Answer`: the answer to the question, with a burn-in and a rate that are the same for all runs. Here
  strict complementarity is asked pointwise; the constants come from compactness.

Three repairs of the printed text, needed to make the statements true or meaningful. Rule (14) can
give the efficient rank 0 (when all eigenvalues of X are at most d); then line 6 of Algorithm 2 has
no feasible point, so the update rank here is max(k, 1), which is still at most r*. The rate in Theorem
4.6 rests on the step sizes μ / (4 L) and δ / (6 L), which must be at most 1, so the minimum here also
has the term 1/2. The burn-in counts start at the second iterate, because the bound 4 L / (t + 1) does not hold
for the starting point.

Assumptions. f is convex on the spectrahedron, G is its gradient in feasible directions, and G is
L-Lipschitz in the Frobenius norm there. Quadratic growth is stated with a nearest minimizer, which
exists because the set of minimizers is compact. The eigenvalue gap is asked to be at least δ, where
the paper has it equal to δ. Steps are counted from 0, so step t here is step
t + 1 of the paper. Not stated: the operation counts and the experiments.
-/

namespace OMA.S_arxiv_2609_08522_c2

open Matrix Finset

/-- Real square matrices of size `n`. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The spectrahedron: positive semidefinite matrices of trace 1. -/
def spec (n : ℕ) : Set (Mat n) := {X | X.PosSemidef ∧ X.trace = 1}

/-- The trace inner product. -/
def ip {n : ℕ} (X Y : Mat n) : ℝ := (Xᵀ * Y).trace

/-- The Frobenius norm. -/
noncomputable def fro {n : ℕ} (X : Mat n) : ℝ := √(ip X X)

/-- The eigenvalues in nonincreasing order with multiplicity, counted from 0: `ev X i` is
`λ_{i+1}(X)`.  Past the last eigenvalue the value is 0. -/
noncomputable def ev {n : ℕ} (X : Mat n) (i : ℕ) : ℝ := (X.charpoly.roots.sort (· ≥ ·)).getD i 0

/-- `V` holds orthonormal eigenvectors of `A` as columns, for the eigenvalues `g` in nondecreasing
order, so the first `k` columns belong to the `k` smallest eigenvalues. -/
def IsEigen {n : ℕ} (A V : Mat n) (g : Fin n → ℝ) : Prop :=
  Vᵀ * V = 1 ∧ Monotone g ∧ A = V * diagonal g * Vᵀ

/-- The `k`-th spectral set of Lemma 2.3: matrices `V_k S V_kᵀ` with `S` in the spectrahedron of size
`k`, where `V_k` holds the first `k` columns of `V`. -/
def face {n : ℕ} (V : Mat n) (k : ℕ) : Set (Mat n) :=
  {W | ∃ S ∈ spec n, (∀ i j : Fin n, k ≤ i.val ∨ k ≤ j.val → S i j = 0) ∧ W = V * S * Vᵀ}

/-- The thresholding rank (Definition 3.5): the number of eigenvalues above `d`. -/
noncomputable def thrRank {n : ℕ} (X : Mat n) (d : ℝ) : ℕ := #{i ∈ range n | d < ev X i}

/-- The efficient rank (14), where `p` is the largest efficient rank so far.  Only the first `p + 1`
eigenvalues of `X` are used. -/
noncomputable def effRank {n : ℕ} (p : ℕ) (X : Mat n) (d : ℝ) : ℕ :=
  if ev X p ≤ d then #{i ∈ range p | d < ev X i} else p + 1

/-- The thresholding mapping (Definition 3.6) of `X` with the eigenvectors `V`, the level `d` and the
rank `k`: `V (Λ_k - d) Vᵀ` plus the missing trace on the first eigenvector. -/
noncomputable def oracle {n : ℕ} (V X : Mat n) (d : ℝ) (k : ℕ) : Mat n :=
  V * diagonal (fun i : Fin n => (if i.val < k then ev X i - d else 0) +
    (if i.val = 0 then 1 + k * d - ∑ j ∈ range k, ev X j else 0)) * Vᵀ

/-- The spectral ball (Definition 3.1): matrices with eigenvalues `λ_i(X) - d + n d l_i`, for `l` in
the unit simplex. -/
def ball {n : ℕ} (X : Mat n) (d : ℝ) : Set (Mat n) :=
  {Y | ∃ (Q : Mat n) (l : Fin n → ℝ), Qᵀ * Q = 1 ∧ (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
    Y = Q * diagonal (fun i : Fin n => ev X i - d + n * d * l i) * Qᵀ}

/-- `f` is convex on the spectrahedron with gradient `G`, and `G` is `L`-Lipschitz there.  Only
derivatives in feasible directions are used. -/
structure Smooth {n : ℕ} (f : Mat n → ℝ) (G : Mat n → Mat n) (L : ℝ) : Prop where
  convex : ConvexOn ℝ (spec n) f
  symm : ∀ X ∈ spec n, (G X).IsSymm
  grad : ∀ X ∈ spec n, ∀ Y ∈ spec n,
    HasDerivWithinAt (fun t : ℝ => f (X + t • (Y - X))) (ip (G X) (Y - X)) (Set.Ici 0) 0
  lip : ∀ X ∈ spec n, ∀ Y ∈ spec n, fro (G X - G Y) ≤ L * fro (X - Y)

/-- The set of minimizers over the spectrahedron. -/
def Opt {n : ℕ} (f : Mat n → ℝ) : Set (Mat n) := {Z | Z ∈ spec n ∧ ∀ Y ∈ spec n, f Z ≤ f Y}

/-- Quadratic growth (Assumption 2.1): the squared distance to the closed set of minimizers is at
most `2 / μ` times the optimality gap. -/
def Growth {n : ℕ} (f : Mat n → ℝ) (μ : ℝ) : Prop :=
  ∀ X ∈ spec n, ∃ Z ∈ Opt f, fro (X - Z) ^ 2 ≤ 2 / μ * (f X - f Z)

/-- Strict complementarity (Assumption 2.2): all minimizers have rank `r`, and if `r < n` then the
gradient there has a gap after its `r` smallest eigenvalues. -/
def Strict {n : ℕ} (f : Mat n → ℝ) (G : Mat n → Mat n) (r : ℕ) : Prop :=
  ∀ Z ∈ Opt f, Z.rank = r ∧ (r < n → ev (G Z) (n - r) < ev (G Z) (n - r - 1))

/-- The same with explicit constants: `l` is a positive lower bound of the smallest nonzero eigenvalue
of the minimizers and `δ` of the gap. -/
def StrictWith {n : ℕ} (f : Mat n → ℝ) (G : Mat n → Mat n) (r : ℕ) (l δ : ℝ) : Prop :=
  0 < l ∧ 0 < δ ∧ ∀ Z ∈ Opt f, Z.rank = r ∧ l ≤ ev Z (r - 1) ∧
    (r < n → ev (G Z) (n - r) + δ ≤ ev (G Z) (n - r - 1))

/-- A rule for the next iterate, given the step number `t`, the current iterate `X`, the eigenvectors
`V` of the gradient, the efficient rank `k`, the oracle point `Y`, and the next iterate `X'`. -/
abbrev Rule (n : ℕ) := ℕ → Mat n → Mat n → ℕ → Mat n → Mat n → Prop

/-- Algorithm 1: a step towards the oracle point, with step size `2 / (t + 2)` (steps are counted from
0 here) or any other step size that does not do worse, such as exact line search. -/
def Erso {n : ℕ} (f : Mat n → ℝ) : Rule n := fun t X _ _ Y X' =>
  ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 ∧ X' = X + η • (Y - X) ∧ f X' ≤ f (X + (2 / (t + 2) : ℝ) • (Y - X))

/-- Algorithm 2: a best point on all segments from `X` to the spectral set of rank `max k 1`. -/
def Corrective {n : ℕ} (f : Mat n → ℝ) : Rule n := fun _ X V k _ X' =>
  (∃ η : ℝ, 0 ≤ η ∧ η ≤ 1 ∧ ∃ W ∈ face V (max k 1), X' = X + η • (W - X)) ∧
  ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ∀ W ∈ face V (max k 1), f X' ≤ f (X + η • (W - X))

/-- A run of the method: iterates `X`, lower bounds `b`, levels `d`, efficient ranks `k`.  The method
knows `μ` but neither `L` nor the rank of the minimizers. -/
structure Run {n : ℕ} (f : Mat n → ℝ) (G : Mat n → Mat n) (μ : ℝ) (rule : Rule n)
    (X : ℕ → Mat n) (b d : ℕ → ℝ) (k : ℕ → ℕ) : Prop where
  start : X 0 ∈ spec n
  low : ∀ Y ∈ spec n, b 0 ≤ f Y
  rank0 : k 0 = 0
  level : ∀ t, d t = √(2 * (f (X t) - b t) / μ)
  rank : ∀ t, k (t + 1) = effRank ((range (t + 1)).sup k) (X t) (d t)
  next : ∀ t, ∃ (V : Mat n) (g : Fin n → ℝ), IsEigen (G (X t)) V g ∧
    b (t + 1) = max (b t)
      (f (X t) + ip (G (X t)) (oracle V (X t) (d t) (k (t + 1)) - X t)) ∧
    rule t (X t) V (k (t + 1)) (oracle V (X t) (d t) (k (t + 1))) (X (t + 1))

/-- The nonconvex spectral oracle (Lemmas 3.3(4), 3.7 and 4.1). -/
def Oracle : Prop :=
  ∀ (n : ℕ) (X A V : Mat n) (g : Fin n → ℝ) (d : ℝ), X ∈ spec n → IsEigen A V g → 0 < d →
    (∀ Y ∈ spec n, fro (X - Y) ≤ d → Y ∈ ball X d) ∧
    oracle V X d (thrRank X d) ∈ spec n ∩ ball X d ∧
    (∀ Y ∈ spec n ∩ ball X d, ip A (oracle V X d (thrRank X d)) ≤ ip A Y) ∧
    ∀ p : ℕ, effRank p X d ≤ thrRank X d ∧ oracle V X d (effRank p X d) ∈ spec n ∧
      oracle V X d (effRank p X d) ∈ face V (max (effRank p X d) 1) ∧
      ip A (oracle V X d (effRank p X d)) ≤ ip A (oracle V X d (thrRank X d))

/-- Both algorithms can be run from every start. -/
def Runs : Prop :=
  ∀ (n : ℕ) (f : Mat n → ℝ) (G : Mat n → Mat n) (L μ : ℝ) (X₀ : Mat n) (b₀ : ℝ), Smooth f G L →
    0 < μ → X₀ ∈ spec n → (∀ Y ∈ spec n, b₀ ≤ f Y) → ∀ rule ∈ ({Erso f, Corrective f} : Set (Rule n)),
      ∃ X b d k, X 0 = X₀ ∧ b 0 = b₀ ∧ Run f G μ rule X b d k

/-- The sublinear bound and the behaviour of the ranks for both algorithms (Theorems 4.3 and 4.4 and
the first half of Theorem 4.6). -/
def Adaptive : Prop :=
  ∀ (n : ℕ) (f : Mat n → ℝ) (G : Mat n → Mat n) (L μ l δ : ℝ) (r : ℕ), Smooth f G L → 0 < L → 0 < μ →
    Growth f μ → StrictWith f G r l δ → ∀ rule ∈ ({Erso f, Corrective f} : Set (Rule n)),
    ∀ X b d k, Run f G μ rule X b d k → ∀ Z ∈ Opt f,
      (∀ t, X t ∈ spec n ∧ b t ≤ f Z ∧ (1 ≤ t → f (X t) - b t ≤ 4 * L / (t + 1))) ∧
      (∀ t, k (t + 1) ≤ thrRank (X t) (d t) ∧ thrRank (X t) (d t) ≤ r ∧ max (k (t + 1)) 1 ≤ r) ∧
      (∀ t : ℕ, 1 ≤ t → 72 * L / (μ * l ^ 2) ≤ t + 1 → thrRank (X t) (d t) = r) ∧
      (∀ t : ℕ, r + 1 ≤ t → 72 * L / (μ * l ^ 2) + r ≤ t + 1 → k (t + 1) = r)

/-- The linear rate of Algorithm 2 after an explicit finite burn-in (Theorem 4.6). -/
def Linear : Prop :=
  ∀ (n : ℕ) (f : Mat n → ℝ) (G : Mat n → Mat n) (L μ l δ : ℝ) (r : ℕ), Smooth f G L → 0 < L → 0 < μ →
    Growth f μ → StrictWith f G r l δ → ∀ X b d k, Run f G μ (Corrective f) X b d k → ∀ Z ∈ Opt f,
      ∀ t : ℕ, r + 1 ≤ t → 72 * L / (μ * l ^ 2) + r ≤ t + 1 → 72 * L ^ 3 / (μ * δ ^ 2) ≤ t + 1 →
        f (X (t + 1)) - f Z ≤
          (1 - min (1 / 2) (min (μ / (8 * L)) (δ / (12 * L)))) * (f (X t) - f Z)

/-- The answer to the question: under quadratic growth and strict complementarity there are a burn-in
`T` and a rate `q < 1`, the same for all runs of Algorithm 2 from all starts, such that the update
rank never exceeds the rank of the minimizers and the values converge linearly. -/
def Answer : Prop :=
  ∀ (n : ℕ) (f : Mat n → ℝ) (G : Mat n → Mat n) (L μ : ℝ) (r : ℕ), Smooth f G L → 0 < μ →
    Growth f μ → Strict f G r → ∃ (T : ℕ) (q : ℝ), 0 ≤ q ∧ q < 1 ∧
      ∀ X b d k, Run f G μ (Corrective f) X b d k → ∀ Z ∈ Opt f,
        (∀ t, max (k (t + 1)) 1 ≤ r) ∧ (∀ t, T ≤ t → k (t + 1) = r) ∧
        ∀ j, f (X (T + j)) - f Z ≤ q ^ j * (f (X T) - f Z)

theorem main : Oracle ∧ Runs ∧ Adaptive ∧ Linear ∧ Answer := by
  sorry

end OMA.S_arxiv_2609_08522_c2
