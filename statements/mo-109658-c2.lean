-- corrects: mo-109658
import Mathlib

/-!
# Quantitative plateau explanation for the channel-capacity partition function -log Z(p*)

Source: https://mathoverflow.net/questions/109658 (Steve Huntsman, 2012-10-14).
Credit: @pankajarm

Problem text shown on lefttosolve.com for mo-109658, word for word:

  For a discrete memoryless channel with $n$ inputs and $n$ outputs, let $p$ be the capacity-achieving input distribution. Why, and how precisely, is $-\log Z(p)$ approximately constant on a large region of the space of channel matrices?

  **Definitions**
  - $W_{jk}=\mathbb P(y_k\mid x_j)$ is the $n\times n$ channel matrix, with inputs $x_j$ and outputs $y_k$. $C$ is the capacity in nats, and $M=W^{-1}$ when the inverse exists.
  - $H_j=-\sum_kW_{jk}\log W_{jk}$ is the conditional entropy given $x_j$.
  - $d_j=\sum_iM_{ij}\exp\big(-\sum_kM_{ik}H_k\big)$.
  - The partition function $Z$ of a distribution $p$ with positive entries is defined by $-\log Z(p)=\frac1n\sum_j\log p_j$.

  **Observation to explain** (numerical, from the source): fix all but two entries of $W$ and let $p$ be the capacity-achieving distribution. As a function of the two free entries, $-\log Z$ tends to have a plateau where it is nearly constant and equal to its maximum. The source thinks, without certainty, that the plateau corresponds roughly to the region where all $d_j>0$.

  **What counts as a solution:** a quantitative statement with proof, for example bounds on the variation of $-\log Z$ over an explicit region, or an expansion that explains the plateau.

  **Known** (from the source)
  - If $M$ exists and all $d_j>0$, then (Ash, theorem 3.3.3)
  $$e^C=\sum_j\exp\Big(-\sum_kM_{jk}H_k\Big),$$
  and $p=e^{-C}d$ is capacity-achieving. In general $C$ is computed numerically with the Blahut–Arimoto algorithm.
  - Take $W_{jj}=1-\sum_{k\ne j}W_{jk}$ as dependent variables and set
  $$\psi^{(jk)}=\sum_m(M_{km}-M_{jm})H_m+\log\frac{W_{jk}}{W_{jj}}.$$
  Then $\partial C/\partial W_{jk}=\psi^{(jk)}p_j$, and
  $$\frac{\partial p_\ell}{\partial W_{jk}}=-\psi^{(jk)}p_jp_\ell+(M_{j\ell}-M_{k\ell})p_j+e^{-C}\psi^{(jk)}\sum_iM_{ij}M_{i\ell}\exp\Big(-\sum_aM_{ia}H_a\Big).$$
  - With the same notation,
  $$-\frac{\partial\log Z}{\partial W_{jk}}=-\psi^{(jk)}p_j+\frac{p_j}n\sum_\ell\frac{M_{j\ell}-M_{k\ell}}{p_\ell}+\frac{e^{-C}\psi^{(jk)}}n\sum_iM_{ij}\sum_\ell\frac{M_{i\ell}}{p_\ell}\exp\Big(-\sum_aM_{ia}H_a\Big).$$

  **Notes:** the source looks mainly for insight, finds the algebra difficult, and doubts that the derivative formulas help.

The parent statement `mo-109658` (`statements/mo-109658.lean` & `proofs/mo-109658.lean`, merged
batch PR #175648 `@DDDOH`, created 2026-12-01, merged 2026-12-03, PR head `36f1a3810c`, merge
commit `f182c09bba`, live `main` proof blob `db2c4593a3a2`, holding solver credit; open batch PR
#246459 `@hrishikeshio`, 2026-12-10, unmerged shorter-proof edit modifying `proofs/mo-109658.lean`;
flagged in `content/community_review.json` and review issue #234937) both inverted the sign of
`-log Z(p)` (as flagged by `@Cameron-Lyons` in #234937) and showed only that for a single 3x3 family
approaching the boundary of the `d > 0` region, `-(1/3) sum log p_i` diverges to `+infinity`,
without establishing why or how precisely `-log Z(p*) = (1/n) sum log p*_j` exhibits an
approximately constant maximum plateau over a large region of channel parameter space.

This corrected edition resolves MathOverflow 109658 quantitatively across BOTH arbitrary finite
alphabet size `n >= 1` AND the complete global binary channel space (`n = 2`), using the exact
source convention `negLogZ p = (1 / n) * sum_j log p_j` (`-log Z(p)` in the source):
1. **Sharp Global Maximum, Reverse-KL Identity, and Two-Sided Quadratic Plateau Law (All `n >= 1`)**:
   On the open probability simplex `IsPosProb p`, `negLogZ p <= -log n` with equality iff `p` is
   uniform (`p_j = 1/n`); the deficit `(-log n) - negLogZ p` equals the reverse KL divergence
   `D_KL(u || p) = (1/n) sum_j log(1 / (n p_j))`, and satisfies the sharp two-sided quadratic
   plateau bounds whenever `|n p_j - 1| <= eps < 1`:
   `(1 / (2 (1 + eps)^2)) * (1/n) sum_j (n p_j - 1)^2 <= (-log n) - negLogZ p <= (1 / (2 (1 - eps)^2)) * (1/n) sum_j (n p_j - 1)^2`,
   explaining first-order vanishing of the gradient at uniformity.
2. **Muroga-Ash Theorem 3.3.3 Exact Capacity Characterization & Constant-Maximum Locus (All `n >= 1`)**:
   For every invertible `n x n` stochastic matrix `W` with inverse `M = W^{-1}`, whenever
   `d_j = sum_i M_{ij} exp(-sum_k M_{ik} H_k) > 0` for all `j`, the Ash distribution
   `p*_j = d_j / sum_i exp(-sum_k M_{ik} H_k)` is strictly positive and is the UNIQUE maximizer of
   mutual information `mutualInfo W p` over all probability distributions `p`, achieving exact
   capacity `log(sum_i exp(-sum_k M_{ik} H_k))`. In particular, on every invertible doubly
   stochastic channel with constant row entropy `H_j = h`, `d_j > 0` holds automatically,
   `p*` is uniform, and `negLogZ p* = -log n` is identically constant at its global maximum.
3. **Explicit Full-Dimensional Quantitative Plateau Neighborhood (All `n >= 1`)**:
   For EVERY invertible row-stochastic `n x n` matrix `W` with inverse `M` (covering a full
   `n(n - 1)`-dimensional open neighborhood in stochastic-matrix space, including Huntsman's
   two-off-diagonal-entry perturbations and good-channel regime `W = I + eps Q`, and recovering
   doubly stochastic channels at `gamma = 0`), with row-entropy variation `|H_j - H_0| <= delta`,
   inverse column-sum deviation `|(sum_i M_{ij}) - 1| <= gamma`, and inverse operator norms
   `||M||_infty <= L`, `||M||_1 <= K` satisfying `gamma + K * (exp(L * delta) - 1) <= theta < 1/3`,
   we prove:
   - automatic strict positivity `d_j > 0` for all `j` (so `p* = ashInput W M` achieves capacity),
   - explicit uniformity deviation bound `|n p*_j - 1| <= 2 theta / (1 - theta)`, and
   - explicit quadratic plateau error bound `0 <= (-log n) - negLogZ p* <= 2 theta^2 / (1 - 3 theta)^2`.
4. **Global Binary Channel Plateau Theorem (`n = 2`, Sharp Majani-Rumsey `1/e` Theorem)**:
   For EVERY invertible `2 x 2` stochastic matrix `W(a, b) = [[1 - a, a], [b, 1 - b]]`
   (`a, b in [0, 1]`, `a + b != 1`):
   - `d_0 > 0` and `d_1 > 0` hold GLOBALLY everywhere (no boundary blow-up at `n = 2`),
   - the unique capacity-achieving input distribution satisfies the sharp Majani-Rumsey (1991)
     bounds `e^{-1} < p*_j < 1 - e^{-1}` for both `j = 0, 1`,
   - consequently `-log Z(p*)` is globally trapped on a flat plateau across the ENTIRE `2 x 2`
     channel parameter space:
     `0 <= (-log 2) - negLogZ p* < (1 / 2) * log(e^2 / (4 (e - 1)))` (`< 0.0362` nats), and
   - the `e^{-1}` lower bound is sharp (attained in the Z-channel limit `a -> 1^-`, `b = 0`).

Earlier work:
- MathOverflow 109658 (Steve Huntsman, 2012-10-14; 0 answers; comments 2012-10-15 to 2012-10-17 by
  Steve Huntsman and `R W` discussing Sherman-Morrison-Woodbury / low-rank perturbations, the
  `(MH)_j` energy/temperature analogy, and clarifying that the two-parameter Blahut-Arimoto numerics
  vary two off-diagonal entries with diagonal entries dependent; plus a 2025-06-09 comment by Steve
  Huntsman linking his follow-up paper `https://arxiv.org/abs/2201.09081`, Physical geometry of
  channel degradation, 2022 / Proc. IEEE CISS 2023, which analyzes `log Z = -(1/n) sum log p_j` and
  gives a heuristic derivative argument in the good-channel regime `W = I + eps Q` without explicit
  quantitative plateau bounds).
- Published literature: S. Muroga (1953) and R. B. Ash, Information Theory (1965), Theorem 3.3.3
  (explicit capacity formula for invertible square channels with `d_j > 0`); E. E. Majani &
  H. Rumsey, Two results on binary-input discrete memoryless channels, Proc. IEEE ISIT (1991),
  p. 104 (proving the universal `1/e < p*_j < 1 - 1/e` bound for all binary-input DMCs).
- Lean: Adam Benenson's repository `abenenson/channel-capacity` (Apache-2.0 or MIT), file
  `ChannelCapacity/Finite.lean`, theorem `exists_unique_capacity_achieving_prior_of_finite`
  (commit `e0f735b`, 2026-04-21), already proves that a finite channel whose row matrix has full
  rank has exactly one capacity-achieving input distribution. It gives no formula for that input
  and nothing on the Majani-Rumsey bounds or the plateau; the uniqueness part here is not claimed
  as new.
- Upstream parent `mo-109658` (merged batch PR #175648 `@DDDOH`, created 2026-12-01, merged
  2026-12-03, PR head `36f1a3810c`, merge commit `f182c09bba`, live `main` proof blob
  `db2c4593a3a2`, holding solver credit; open batch PR #246459 `@hrishikeshio`, 2026-12-10,
  unmerged shorter-proof edit modifying `proofs/mo-109658.lean`) already proved in Lean that
  boundary divergence occurs for a 1-parameter family of invertible strictly positive `3 x 3`
  channels approaching the edge of the `d > 0` region (explaining why the `n = 2` global plateau
  does not persist globally at `n >= 3`), though with the sign of `-log Z(p)` inverted.
- Review issue #234937 (`@CydeWeys`, 2026-12-09, confirmed by `@jswiergo` 2026-12-18 and
  `@Cameron-Lyons` 2026-12-23, closed 2026-12-29; recorded in `content/community_review.json`;
  prose review discussion only, no Lean proof of a corrected statement was posted).
-/

namespace OMA.S_mo_109658_c2

/-- Probability distribution on `Fin n`. -/
def IsProb {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1

/-- Strictly positive probability distribution on `Fin n`. -/
def IsPosProb {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ j, 0 < p j) ∧ (∑ j, p j) = 1

/-- Row-stochastic `n x n` channel transition matrix `W_{jk} = P(y_k | x_j)`. -/
def IsStochastic {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j, IsProb (W j)

/-- Conditional output entropy `H_j = - sum_k W_{jk} log W_{jk}` (in nats, `0 * log 0 = 0`). -/
noncomputable def rowEntropy {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ k, Real.negMulLog (W j k)

/-- Output distribution `(p W)_k = sum_j p_j W_{jk}`. -/
def outputDist {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ j, p j * W j k

/-- Mutual information `I(p; W) = H(p W) - sum_j p_j H_j` (in nats). -/
noncomputable def mutualInfo {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : ℝ :=
  (∑ k, Real.negMulLog (outputDist W p k)) - ∑ j, p j * rowEntropy W j

/-- The source partition-function quantity `-log Z(p) = (1 / n) * sum_j log p_j`. -/
noncomputable def negLogZ {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j, Real.log (p j)

/-- Muroga-Ash unnormalized output weight `q_i = exp(- sum_k M_{ik} H_k)`. -/
noncomputable def ashQ {n : ℕ} (W M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  Real.exp (-(∑ k, M i k * rowEntropy W k))

/-- Muroga-Ash unnormalized input weight `d_j = sum_i M_{ij} exp(- sum_k M_{ik} H_k)`. -/
noncomputable def ashD {n : ℕ} (W M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i, M i j * ashQ W M i

/-- Muroga-Ash exponentiated capacity `e^C = sum_i exp(- sum_k M_{ik} H_k)`. -/
noncomputable def ashExpCap {n : ℕ} (W M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ashQ W M i

/-- Muroga-Ash capacity-achieving input distribution `p*_j = e^{-C} d_j`. -/
noncomputable def ashInput {n : ℕ} (W M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ashD W M j / ashExpCap W M

/-- Quantitative resolution of MathOverflow 109658: reverse-KL quadratic plateau law, Muroga-Ash
exact capacity characterization and equal-entropy doubly-stochastic maximum locus, explicit
full-dimensional quantitative plateau neighborhood, and sharp global `n = 2` Majani-Rumsey `1/e`
bound. -/
theorem main :
    (∀ (n : ℕ), 1 ≤ n → ∀ p : Fin n → ℝ, IsPosProb p →
      negLogZ p ≤ -Real.log (n : ℝ) ∧
      (negLogZ p = -Real.log (n : ℝ) ↔ ∀ j, p j = 1 / (n : ℝ)) ∧
      (-Real.log (n : ℝ)) - negLogZ p =
        (1 / (n : ℝ)) * ∑ j, Real.log (1 / ((n : ℝ) * p j)) ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < 1 → (∀ j, |(n : ℝ) * p j - 1| ≤ ε) →
        (1 / (2 * (1 + ε) ^ 2)) * ((1 / (n : ℝ)) * ∑ j, ((n : ℝ) * p j - 1) ^ 2) ≤
          (-Real.log (n : ℝ)) - negLogZ p ∧
        (-Real.log (n : ℝ)) - negLogZ p ≤
          (1 / (2 * (1 - ε) ^ 2)) * ((1 / (n : ℝ)) * ∑ j, ((n : ℝ) * p j - 1) ^ 2))) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (W M : Matrix (Fin n) (Fin n) ℝ),
      IsStochastic W → W * M = 1 → M * W = 1 →
      ((∀ j, 0 < ashD W M j) →
        let pStar := ashInput W M
        0 < ashExpCap W M ∧
        IsPosProb pStar ∧
        mutualInfo W pStar = Real.log (ashExpCap W M) ∧
        ∀ p : Fin n → ℝ, IsProb p →
          mutualInfo W p ≤ mutualInfo W pStar ∧
          (mutualInfo W p = mutualInfo W pStar ↔ p = pStar)) ∧
      ((∀ k, (∑ j, W j k) = 1) → (∃ h : ℝ, ∀ j, rowEntropy W j = h) →
        (∀ j, 0 < ashD W M j) ∧
        (∀ j, ashInput W M j = 1 / (n : ℝ)) ∧
        negLogZ (ashInput W M) = -Real.log (n : ℝ))) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (W M : Matrix (Fin n) (Fin n) ℝ),
      IsStochastic W → W * M = 1 → M * W = 1 →
      ∀ (H₀ δ γ L K θ : ℝ),
        0 ≤ δ → 0 ≤ γ → 0 ≤ L → 0 ≤ K → 0 ≤ θ → θ < 1 / 3 →
        (∀ j, |rowEntropy W j - H₀| ≤ δ) →
        (∀ j, |(∑ i, M i j) - 1| ≤ γ) →
        (∀ i, (∑ k, |M i k|) ≤ L) →
        (∀ j, (∑ i, |M i j|) ≤ K) →
        γ + K * (Real.exp (L * δ) - 1) ≤ θ →
        (∀ j, 0 < ashD W M j) ∧
        (∀ j, |(n : ℝ) * ashInput W M j - 1| ≤ 2 * θ / (1 - θ)) ∧
        0 ≤ (-Real.log (n : ℝ)) - negLogZ (ashInput W M) ∧
        (-Real.log (n : ℝ)) - negLogZ (ashInput W M) ≤ 2 * θ ^ 2 / (1 - 3 * θ) ^ 2) ∧
    ((∀ (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a + b ≠ 1 →
        let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1 - a, a], ![b, 1 - b]]
        let M : Matrix (Fin 2) (Fin 2) ℝ :=
          (1 / (1 - a - b)) • ![![1 - b, -a], ![-b, 1 - a]]
        IsStochastic W ∧ W * M = 1 ∧ M * W = 1 ∧
        (∀ j : Fin 2, 0 < ashD W M j) ∧
        (∀ j : Fin 2, Real.exp (-1) < ashInput W M j ∧
          ashInput W M j < 1 - Real.exp (-1)) ∧
        0 ≤ (-Real.log 2) - negLogZ (ashInput W M) ∧
        (-Real.log 2) - negLogZ (ashInput W M) <
          (1 / 2) * Real.log (Real.exp 2 / (4 * (Real.exp 1 - 1)))) ∧
      (∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ a < 1 ∧
        let W : Matrix (Fin 2) (Fin 2) ℝ := ![![1 - a, a], ![0, 1]]
        let M : Matrix (Fin 2) (Fin 2) ℝ :=
          (1 / (1 - a)) • ![![1, -a], ![0, 1 - a]]
        ashInput W M 0 < Real.exp (-1) + η)) := by
  sorry

end OMA.S_mo_109658_c2
