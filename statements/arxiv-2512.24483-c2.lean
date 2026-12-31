-- corrects: arxiv-2512.24483
import Mathlib

/-!
# Exact decentralized optimization over time-varying broadcast networks (Liang, Song, Yuan)

Source: https://arxiv.org/abs/2512.24483 (Liyuan Liang, Yilong Song and Kun Yuan, Decentralized
Optimization over Time-Varying Row-Stochastic Digraphs), Proposition 1, Theorem 1, formula (16)
and Theorem 2, for Algorithms 1 (PULM) and 2 (PULM-DGD).

The problem asks for a decentralized optimization algorithm that converges exactly, that is, for
the objective in which every node has equal weight, over every admissible sequence of time-varying
digraphs, using only row-stochastic mixing matrices, with a proof.

Earlier work. The algorithms and the theorems are those of the paper; only this Lean statement and
its proof are claimed here. The parent statement arxiv-2512.24483 (merged proof by
@bigdegenenergy, pull request 250182) is the auxiliary Lemma 1 of the paper with the bound (13);
the review of the parent (issue 266973, @CydeWeys) notes that the convergence theorems are not
stated. This edition states them.

The model.
* `Network n τ Bt E A`: Assumptions 1 to 3. `E k j i` means that node i hears node j in round k;
  every node hears itself, the union of the edges over any Bt consecutive rounds is strongly
  connected, and the matrix A k is row-stochastic, zero off the edges and at least τ on them.
* `node`: what one node does in one round (lines 5 to 7 of Algorithm 1, lines 8 to 10 of
  Algorithm 2). It uses only its own row of the mixing matrix, its own index, n, its own fixed
  vector c, and the pairs (z, w) that it hears. In Algorithm 1 the vector c is the initial vector
  of the node; in Algorithm 2 it is -γ times the local gradient, which turns the update
  z + γ d g of the paper into z - d c.
* `rounds`: the state of all nodes after r rounds. `pulm` is Algorithm 1 and `dgd` Algorithm 2.
  In `dgd` the inner loops use consecutive matrices of the sequence, each of them once.

What is stated.
* Proposition 1: for a network with n ≥ 2 there are 0 < B ≤ n Bt and η in [τ^B, 1) such that every
  product of B consecutive mixing matrices has all entries at least η.
* For all nonnegative row-stochastic matrices with such B and η (whatever the graphs are):
  Theorem 1, the largest error of the weights is non-increasing and the Frobenius error after K
  rounds is at most n / (1 - η) · (1 - η)^(K/B); formula (16), the same bound for the output of
  Algorithm 1 against the exact average.
* Theorem 2, for local objectives that are bounded below and differentiable with L-Lipschitz
  gradients, not assumed convex: with step size 0 < γ ≤ (1 - η)² / (16 n² (1 + 12 n) L) and inner
  round numbers R k as in the paper, the average of the squared gradient norms of the mean
  objective F at the mean iterate, over the first K outer steps, is at most
  18 (F(x⁰) - f*) / (γ K). With the smallest such R k the number of rounds in the first K outer
  steps is at most K max(ln K, ln(3 C_A)) / ln(1/β) + K.
* Exactness at each node. The paper states (31) for the mean iterate. Added here, from the same
  estimates: the iterates of all nodes approach each other, the gradient of F tends to zero along
  the iterates of every node, so every cluster point of the iterates of a node is a stationary
  point of F, and a global minimizer of F if F is convex. No convergence of the iterates
  themselves is claimed.

Notation of the paper: C_W = n / (1 - η), C_A = n^(3/2) η⁻¹ (1 + η) / (1 - η), β = (1 - η)^(1/B),
f* = (1/n) ∑ inf fᵢ. "The largest error is non-increasing" is stated with a supremum over the
finitely many entries. The experiments and Proposition 2 (the biased limit of plain gossip, which
the algorithm avoids) are not stated.
-/

namespace OMA.S_arxiv_2512_24483_c2

open Matrix Finset Filter Topology

/-- Assumptions 1 to 3: a time-varying broadcast network with compatible mixing matrices. -/
structure Network (n : ℕ) (τ : ℝ) (Bt : ℕ) (E : ℕ → Fin n → Fin n → Prop)
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- the union graph over each window of `Bt` rounds is strongly connected -/
  conn : ∀ k i j, Relation.ReflTransGen (fun u v => ∃ l, k ≤ l ∧ l < k + Bt ∧ E l u v) i j
  /-- every node has a self-loop in every round -/
  loop : ∀ k i, E k i i
  /-- row-stochastic -/
  row : ∀ k i, ∑ j, A k i j = 1
  /-- no weight off the edges -/
  off : ∀ k i j, ¬ E k j i → A k i j = 0
  /-- weight at least `τ` on the edges -/
  low : ∀ k i j, E k j i → τ ≤ A k i j

/-- The product `A (k + s - 1) * ⋯ * A (k + 1) * A k` of `s` consecutive matrices. -/
def window {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | s + 1 => A (k + s) * window A k s

section Algorithms

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

/-- One round at node `i`: gossip with the received weights `a`, then reset the weight of the own
vector `c` to `1 / n`. The state of a node is a pair `(z, w)`. -/
noncomputable def node (i : Fin n) (a : Fin n → ℝ) (c : V) (s : Fin n → V × (Fin n → ℝ)) :
    V × (Fin n → ℝ) :=
  let z := ∑ j, a j • (s j).1
  let w := ∑ j, a j • (s j).2
  let d := w i - 1 / n
  (z - d • c, w - d • Pi.single i 1)

/-- The states of all nodes after `r` rounds, started with `z = z₀ i` and `w = e_i`. -/
noncomputable def rounds (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (c z₀ : Fin n → V) :
    ℕ → Fin n → V × (Fin n → ℝ)
  | 0 => fun i => (z₀ i, Pi.single i 1)
  | r + 1 => fun i => node i (A r i) (c i) (rounds A c z₀ r)

/-- Algorithm 1 (PULM): the output at node `i` after `K` rounds. -/
noncomputable def pulm (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → V) (K : ℕ) (i : Fin n) : V :=
  (rounds A x x K i).1

/-- The weights `W^(K)` of Algorithm 1: node `i` holds `∑ j, weights A K i j • x j`. -/
noncomputable def weights (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (K : ℕ) (i j : Fin n) : ℝ :=
  (rounds A (0 : Fin n → ℝ) 0 K i).2 j

end Algorithms

/-- Algorithm 2 (PULM-DGD): the iterate of node `i` after `k` outer steps, with step size `γ`,
`R k` inner rounds in step `k` and common starting point `x₀`. -/
noncomputable def dgd {n d : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) (R : ℕ → ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin n → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ => x₀
  | k + 1 => fun i =>
      (rounds (fun r => A (∑ j ∈ range k, R j + r))
        (fun j => -(γ • gradient (f j) (dgd A f γ R x₀ k j)))
        (fun j => dgd A f γ R x₀ k j - γ • gradient (f j) (dgd A f γ R x₀ k j)) (R k) i).1

/-- The average of `n` vectors. -/
noncomputable def mean {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V] (x : Fin n → V) : V :=
  (1 / n : ℝ) • ∑ i, x i

/-- `C_W`. -/
noncomputable def CW (n : ℕ) (η : ℝ) : ℝ := n / (1 - η)

/-- `C_A`. -/
noncomputable def CA (n : ℕ) (η : ℝ) : ℝ := (n : ℝ) ^ (3 / 2 : ℝ) * η⁻¹ * ((1 + η) / (1 - η))

/-- `β`. -/
noncomputable def rate (B : ℕ) (η : ℝ) : ℝ := (1 - η) ^ (1 / B : ℝ)

/-- The lower bound for the number of inner rounds in outer step `k`. -/
noncomputable def need (n B : ℕ) (η : ℝ) (k : ℕ) : ℝ :=
  max (max (Real.log (3 * CA n η) / Real.log (1 / rate B η))
    (Real.log (CW n η) / Real.log (1 / rate B η))) (Real.log (1 + k) / Real.log (1 / rate B η))

/-- PULM and PULM-DGD converge exactly over time-varying broadcast networks. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    -- Proposition 1
    (∀ (τ : ℝ) (Bt : ℕ) (E : ℕ → Fin n → Fin n → Prop) (A : ℕ → Matrix (Fin n) (Fin n) ℝ),
      0 < τ → 0 < Bt → Network n τ Bt E A →
      ∃ (B : ℕ) (η : ℝ), 0 < B ∧ B ≤ n * Bt ∧ τ ^ B ≤ η ∧ η < 1 ∧
        ∀ k i j, η ≤ window A k B i j) ∧
    ∀ (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ) (η : ℝ),
      (∀ k i j, 0 ≤ A k i j) → (∀ k i, ∑ j, A k i j = 1) →
      0 < B → 0 < η → η < 1 → (∀ k i j, η ≤ window A k B i j) →
      -- Theorem 1
      (Antitone fun k => ⨆ p : Fin n × Fin n, |weights A k p.1 p.2 - 1 / n|) ∧
      (∀ K : ℕ, √(∑ i, ∑ j, (weights A K i j - 1 / n) ^ 2) ≤
        n / (1 - η) * (1 - η) ^ (K / B : ℝ)) ∧
      ∀ d : ℕ,
        -- formula (16)
        (∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ),
          √(∑ i, ‖pulm A x K i - mean x‖ ^ 2) ≤
            n / (1 - η) * (1 - η) ^ (K / B : ℝ) * √(∑ i, ‖x i‖ ^ 2)) ∧
        -- Theorem 2
        ∀ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
          (R : ℕ → ℕ),
          (∀ i, Differentiable ℝ (f i)) → (∀ i, BddBelow (Set.range (f i))) → 0 < L →
          (∀ i x y, ‖gradient (f i) x - gradient (f i) y‖ ≤ L * ‖x - y‖) →
          0 < γ → γ ≤ (1 - η) ^ 2 / (16 * n ^ 2 * (1 + 12 * n) * L) →
          (∀ k, need n B η k ≤ R k) →
          let F := fun y => mean fun i => f i y
          let x := dgd A f γ R x₀
          (∀ K : ℕ, 0 < K → (1 / K : ℝ) * ∑ k ∈ range K, ‖gradient F (mean (x k))‖ ^ 2 ≤
            18 * (F x₀ - mean fun i => ⨅ y, f i y) / (γ * K)) ∧
          ((∀ k, R k = ⌈need n B η k⌉₊) → ∀ K : ℕ, 0 < K → (∑ k ∈ range K, R k : ℝ) ≤
            K * max (Real.log K) (Real.log (3 * CA n η)) / Real.log (1 / rate B η) + K) ∧
          -- exactness at each node
          ∀ i, Tendsto (fun k => x k i - mean (x k)) atTop (𝓝 0) ∧
            Tendsto (fun k => gradient F (x k i)) atTop (𝓝 0) ∧
            ∀ y, MapClusterPt y atTop (fun k => x k i) →
              gradient F y = 0 ∧ (ConvexOn ℝ Set.univ F → ∀ z, F y ≤ F z) := by
  sorry

end OMA.S_arxiv_2512_24483_c2
