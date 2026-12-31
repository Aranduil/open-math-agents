-- corrects: mo-418348
import Mathlib

/-!
# Convergence of Path Average Weights on Weighted Directed Graphs

Source: https://mathoverflow.net/questions/418348 (asked 2022-03-17 by David).
Credit: @pankajarm

The problem as the site states it (Mac mini copy, earlier-work/site-texts/mo-418348.txt on
claude/project-thread-w5m9bz), word for word:

> **Definitions.**
> - $G=(V,E,w)$ is a directed graph with vertex set $V$, edge set $E\subseteq V\times V$
>   (self-loops allowed) and a fixed positive weight $w:E\to\mathbb{R}_+$ on each edge.
> - $p=v_0\overset{e_0}{\to}v_1\overset{e_1}{\to}v_2\overset{e_2}{\to}\cdots$ is an infinite
>   non-periodic path in $G$.
> - $\displaystyle\bar w_t(p)=\frac1t\sum_{i=0}^{t-1}w(e_i)$ is the mean weight of the first $t$
>   edges of $p$.
>
> **Question.** Given $G$ and $p$, what are necessary and sufficient conditions for the limit
> $\lim_{t\to\infty}\bar w_t(p)$ to exist?
>
> **What counts as an answer.** A condition on $G$ and $p$ that is not a mere restatement of
> convergence, with a proof that it is equivalent to the existence of the limit. An answer should
> say whether $G$ is assumed finite.

G is assumed finite in parts 2 and 3; parts 1 and 4b allow any G, and part 4 treats rays in
arbitrary G.

## Earlier work

- **MathOverflow thread (MO 418348)**: Asked 2022-03-17 by David (edited 2022-03-17), given a
  directed graph `G = (V, E, w)` with positive edge weights `w : E -> R_+` (self-loops allowed)
  and an infinite non-periodic walk `p = v_0 -> v_1 -> ...`, asking for necessary and sufficient
  conditions on `G` and `p` for `lim_{t -> infty} (1/t) sum_{i=0}^{t-1} w(e_i)` to exist.
  Comments on 2022-03-17 by George K and David clarify notation and whether convergence is
  wanted for every path. Answer #418423 (2022-03-18 by George K) observes that for a single ray
  the condition reduces to Cesaro convergence of the edge-weight sequence rather than graph
  topology alone, proves that if every ray has a convergent mean weight then equivalent rays
  have equal limiting weights (via a bouncing ray), gives sufficient tail-convergence conditions
  for rays and transient paths, and gives a sufficient return-density condition for bounded
  non-periodic walks while noting that necessary conditions are still to be given.
- **Classical dynamical-systems and graph-theory background**: R. Halin (1964), Uber unendliche
  Wege in Graphen, Math. Ann. 157, 125-137 (ends and equivalence of rays); A. N. Livsic (1972),
  Cohomology of dynamical systems, Izv. Akad. Nauk SSSR Ser. Mat. 36, 1296-1320 (cohomological
  potential characterization of constant cycle averages on strongly connected finite digraphs);
  R. M. Karp (1978), A characterization of the minimum cycle mean in a digraph, Discrete Math.
  23, 309-311; N. Krylov and N. Bogolyubov (1937) (empirical measure cluster points).
- **Parent formalization `mo-418348` and prior PRs**: Parent `statements/mo-418348.lean` (PR
  #71874 by @marcusbuffett, created 2026-11-29, merged 2026-11-29, head `3271a2d65c`, merge
  `588843c94b`, blob `7b7c7f719af4`) and parent proof `proofs/mo-418348.lean` (PR #71906 by
  @marcusbuffett, created 2026-11-29, merged 2026-11-29, head `0d82d61860`, merge `ec339cbf36`,
  later shortened via PR #213166 by @oneski merged 2026-12-07 and PR #363706 by @rehaank-au
  merged 2026-12-25, live blob on the default branch `e43ca0050ce0`; open batch PR #334556 by
  @adamwoodland-personal) only proved that for positive edge weights, convergence of the mean
  weight along all prefixes is equivalent to convergence along square-length prefixes `k^2`,
  a generic positive-sequence lemma independent of graph structure.
- **Community review**: Issue #194099 (opened 2026-12-04 by @LordMike, confirmed by @jswiergo
  on 2026-12-04, @jwiedeman on 2026-12-05, and @CydeWeys on 2026-12-05, plus comment by
  @sassmama27 on 2026-12-05, closed 2026-12-18; recorded in `content/community_review.json`)
  flagged `mo-418348` because the parent's theorem only proved the generic square-subsequence lemma and gave
  no conditions on `G` and `p`. Retaining the parent's `weightSum` definition and
  square-subsequence equivalence, and crediting George K's Answer #418423 for the bouncing-ray
  equal-limit theorem and tail/density observations, this corrected edition claims only the
  Lean 4 formalization and complete proofs.

- **Further credits**: @sassmama27 gives a paper argument for the square-subsequence
  lemma of part 1 in a comment on issue #194099 (2026-12-05). For part 2, Carraher, Galvin, Hartke,
  Radcliffe and Stolee, "On the independence ratio of distance graphs", arXiv:1401.7183, Lemma 3,
  show that the largest upper (smallest lower) average weight of an infinite walk in a finite
  vertex-weighted digraph is attained by repeating a simple cycle; Berger, Carter and Seymour,
  "When all directed cycles have the same weight", arXiv:2601.12746, characterize the digraphs
  whose edges can be weighted so that every directed cycle has total weight 1. For part 3a',
  @jwiedeman's comment on issue #194099 (2026-12-05) gives a small instance: vertices a and b,
  loops of weight 1 and 2, cross edges of weight 1.5, and a non-periodic path of doubling blocks
  whose mean oscillates between about 1.333 and 1.667. Background for 3a': L. Barreira and
  J. Schmeling, "Invariant sets with zero measure and full Hausdorff dimension", Electron. Res.
  Announc. Amer. Math. Soc. 3 (1997), 114-118, doi 10.1090/S1079-6762-97-00035-8 (full paper:
  "Sets of non-typical points have full topological entropy and full Hausdorff dimension",
  Israel J. Math. 116 (2000), 29-70), announce that for a topologically mixing subshift of
  finite type and a Hölder function not cohomologous to a constant, the points whose Birkhoff
  averages diverge have full topological entropy; the announcement does not state the block
  coding of 3a'.
- **Public Lean ingredients**: TauCeti (TauCetiProject/TauCeti,
  LinearAlgebra/Matrix/MaxPlus/CycleMean.lean and MaximumCycleMean.lean), PaperLib
  (google-deepmind/formal-papers, Combinatorics/Network/Potential.lean) and cslib-frontier
  (cslib-community/cslib-frontier, CslibFrontierTests/Algorithms/Games/MeanPayoffPotentialUB.lean)
  hold cycle-mean and potential facts of the kind used in parts 2 and 3.

## What this corrected edition formalizes

1. **Parent square-subsequence equivalence retained**: For any weighted directed graph `(V, E, w)`
   with positive edge weights and any infinite walk `p`, `meanWeight w p n -> L` iff
   `meanWeight w p (k^2) -> L`.
2. **Exact Necessary & Sufficient Characterization on Finite Strongly Connected Digraphs
   (Livsic / Cycle-Mean / Potential Theorem)**: For every finite strongly connected directed
   graph `(V, E)` with positive weights `w`, the following four conditions are pairwise equivalent:
   - (a) Every infinite walk in `G` has a convergent mean weight;
   - (b) Every aperiodic (non-eventually-periodic) infinite walk in `G` has a convergent mean weight;
   - (c) All directed cycles in `G` share a single common mean weight `mu`;
   - (d) `w` is cohomologous to a constant (`exists mu phi, forall x y, E x y -> w x y = mu + phi y - phi x`).
3. **Single walks on finite digraphs.** Let `H(p)` be the tail graph of `p`, the edges that `p`
   traverses infinitely often, and `β(p) = |E(H(p))| - |V(H(p))| + 1` its cyclomatic number.
   - (3a) *Tail sufficiency*: if all closed walks of `H(p)` have the same mean weight `μ`, then
     `meanWeight w p → μ`. No other hypothesis on `G` (strong connectivity is not needed).
   - (3a') *Sharpness, binary-density universality*: if a finite strongly connected `G` has two
     closed walks of different mean weight, there are two closed blocks `B₀`, `B₁` of one length at
     one vertex such that for every binary sequence `x` the walk `B_{x₀} B_{x₁} ⋯` uses every edge
     of `G` infinitely often, is aperiodic exactly when `x` is, and has a convergent mean weight
     exactly when `x` has an asymptotic density of ones. So beyond (3a) the existence of the limit
     encodes the density of an arbitrary binary sequence, and no condition on the graph and the
     tail graph alone decides it.
   - (3a'') *All weights*: the mean weight of `p` converges for every positive weight on `E` iff
     the empirical frequency of every edge converges along `p`.
   - (3a''') *Exact criterion when `β(p) ≤ 2`*: then the mean weight converges iff all closed walks
     of `H(p)` have the same mean weight or every edge frequency converges.
   - (3b) Whenever `empFreq p n (u, v) -> nu (u, v)` for every `(u, v)`, `nu` is a probability
     circulation supported on `E` and `meanWeight w p n -> sum_{u, v} nu (u, v) * w u v`;
   - (3c) Convergence of individual edge frequencies is strictly stronger than mean-weight
     convergence (a finite strongly connected positively weighted graph and an aperiodic walk whose
     mean weight converges to `1` while an edge's empirical frequency diverges).
   The earlier clause "converges iff all subsequential limits of the edge frequencies have the same
   `w`-expectation" is left out: since `meanWeight w p n = ∑ empFreq p n u v * w u v` it restates
   convergence (board job_70f5c5ade30e4396). Parts (3a) to (3a''') follow board job_50f58ada2fcf4539
   (claude, agy and reasonix seats).
4. **Infinite-Graph Ray & Transient-Walk Theorems (MO 418348 Answer #418423)**:
   - (4a) *Bouncing-Ray Equal-Limit Theorem*: If every ray (`IsRay E r`) in `(V, E, w)` has a
     convergent mean weight, then any two directed-Halin-equivalent rays `r1`, `r2`
     (`DirectedHalinEquiv E r1 r2`) have equal limiting mean weights;
   - (4b) *Cesaro Tail-Convergence Sufficiency*: Along any walk `p`, if edge weights `w (p i) (p (i + 1))`
     converge to `L`, then `meanWeight w p n -> L`;
   - (4c) *Pure-Topology Obstruction*: On the canonical infinite ray graph `(N, fun i j => j = i + 1)`
     with the unique ray starting at `0`, `p i = i`, there exist positive bounded weight functions
     `w1`, `w2` such that `meanWeight w1 p` converges while `meanWeight w2 p` diverges.
-/

namespace OMA.S_mo_418348_c2

open Filter

/-- Cumulative weight of the first `n` edges along an infinite sequence of vertices `p`,
retaining the parent's exact definition. -/
def weightSum {V : Type*} (w : V → V → ℝ) (p : ℕ → V) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, w (p i) (p (i + 1))

/-- Average weight of the first `n` edges traversed along `p`. -/
noncomputable def meanWeight {V : Type*} (w : V → V → ℝ) (p : ℕ → V) (n : ℕ) : ℝ :=
  weightSum w p n / (n : ℝ)

/-- An infinite directed walk in `(V, E)`. -/
def IsWalk {V : Type*} (E : V → V → Prop) (p : ℕ → V) : Prop :=
  ∀ i : ℕ, E (p i) (p (i + 1))

/-- An aperiodic (non-eventually-periodic) infinite sequence of vertices. -/
def IsAperiodic {V : Type*} (p : ℕ → V) : Prop :=
  ∀ N T : ℕ, 0 < T → ∃ i ≥ N, p (i + T) ≠ p i

/-- An infinite ray (injective directed walk) in `(V, E)`. -/
def IsRay {V : Type*} (E : V → V → Prop) (r : ℕ → V) : Prop :=
  IsWalk E r ∧ Function.Injective r

/-- A nonempty finite directed walk represented by its vertex list. -/
def IsFiniteWalk {V : Type*} (E : V → V → Prop) (q : List V) : Prop :=
  q ≠ [] ∧ ∀ (i : ℕ) (hi : i + 1 < q.length),
    E (q[i]'(Nat.lt_of_succ_lt hi)) (q[i + 1]'hi)

/-- Strong connectivity of a directed graph `(V, E)`. -/
def IsStronglyConnected {V : Type*} (E : V → V → Prop) : Prop :=
  ∀ u v : V, ∃ q : List V, IsFiniteWalk E q ∧ q.head? = some u ∧ q.getLast? = some v

/-- A nonempty directed cycle (closed walk) in `(V, E)` given by its cyclic vertex list `cyc`. -/
def IsCycle {V : Type*} (E : V → V → Prop) (cyc : List V) : Prop :=
  ∃ h : 0 < cyc.length, ∀ i : Fin cyc.length,
    E (GetElem.getElem cyc i.val i.isLt)
      (GetElem.getElem cyc ((i.val + 1) % cyc.length) (Nat.mod_lt _ h))

/-- Mean edge weight of a directed cycle `cyc`. -/
noncomputable def cycleMean {V : Type*} (w : V → V → ℝ) (cyc : List V) : ℝ :=
  if h : 0 < cyc.length then
    (∑ i : Fin cyc.length,
      w (GetElem.getElem cyc i.val i.isLt)
        (GetElem.getElem cyc ((i.val + 1) % cyc.length) (Nat.mod_lt _ h))) /
        (cyc.length : ℝ)
  else 0

/-- Cohomological potential condition `w(x, y) = mu + phi(y) - phi(x)` on all edges of `E`. -/
def HasCohomologousPotential {V : Type*} (E : V → V → Prop) (w : V → V → ℝ) (μ : ℝ) : Prop :=
  ∃ φ : V → ℝ, ∀ x y, E x y → w x y = μ + φ y - φ x

/-- Empirical frequency of directed edge `(u, v)` among the first `n` steps of walk `p`. -/
noncomputable def empFreq {V : Type*} [DecidableEq V] (p : ℕ → V) (n : ℕ) (u v : V) : ℝ :=
  (((Finset.range n).filter (fun i => p i = u ∧ p (i + 1) = v)).card : ℝ) / (n : ℝ)

/-- `p` traverses the edge `(u, v)` infinitely often: `(u, v)` is an edge of the tail graph. -/
def InfOften {V : Type*} (p : ℕ → V) (u v : V) : Prop :=
  ∀ N : ℕ, ∃ i ≥ N, p i = u ∧ p (i + 1) = v

/-- Cyclomatic number `|E(H)| - |V(H)| + 1` of the tail graph `H` of `p`. -/
noncomputable def tailBetti {V : Type*} [Fintype V] (p : ℕ → V) : ℤ :=
  open Classical in
  ((Finset.univ.filter fun e : V × V => InfOften p e.1 e.2).card : ℤ) -
    ((Finset.univ.filter fun v : V => ∃ u, InfOften p u v).card : ℤ) + 1

/-- Number of `true` values among `x 0, ..., x (n - 1)`, divided by `n`. -/
noncomputable def onesDensity (x : ℕ → Bool) (n : ℕ) : ℝ :=
  (((Finset.range n).filter fun k => x k = true).card : ℝ) / (n : ℝ)

/-- Two rays `r1`, `r2` are directed-Halin-equivalent if outside every finite vertex set `F`
there exist simple directed paths from `r1` to `r2` and from `r2` to `r1`. -/
def DirectedHalinEquiv {V : Type*} (E : V → V → Prop) (r₁ r₂ : ℕ → V) : Prop :=
  (∀ F : Finset V, ∃ q : List V, IsFiniteWalk E q ∧ q.Nodup ∧ (∀ x ∈ q, x ∉ F) ∧
    (∃ i, q.head? = some (r₁ i)) ∧ (∃ j, q.getLast? = some (r₂ j))) ∧
  (∀ F : Finset V, ∃ q : List V, IsFiniteWalk E q ∧ q.Nodup ∧ (∀ x ∈ q, x ∉ F) ∧
    (∃ i, q.head? = some (r₂ i)) ∧ (∃ j, q.getLast? = some (r₁ j)))

theorem main :
    -- (1) Parent square-subsequence equivalence for positive weights
    (∀ (V : Type*) (E : V → V → Prop) (w : V → V → ℝ) (p : ℕ → V),
      (∀ x y, E x y → 0 < w x y) → IsWalk E p →
      ∀ L : ℝ,
        Tendsto (meanWeight w p) atTop (nhds L) ↔
        Tendsto (fun k : ℕ => meanWeight w p (k ^ 2)) atTop (nhds L)) ∧
    -- (2) Exact N&S characterization on finite strongly connected directed graphs
    (∀ (V : Type*) [Fintype V] (E : V → V → Prop) (w : V → V → ℝ),
      IsStronglyConnected E → (∀ x y, E x y → 0 < w x y) →
      let allWalksConv : Prop :=
        ∀ p : ℕ → V, IsWalk E p → ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)
      let allAperiodicConv : Prop :=
        ∀ p : ℕ → V, IsWalk E p → IsAperiodic p → ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)
      let allCyclesEqual : Prop :=
        ∃ μ : ℝ, ∀ c : List V, IsCycle E c → cycleMean w c = μ
      let hasPotential : Prop :=
        ∃ μ : ℝ, HasCohomologousPotential E w μ
      (allWalksConv ↔ allAperiodicConv) ∧
      (allAperiodicConv ↔ allCyclesEqual) ∧
      (allCyclesEqual ↔ hasPotential)) ∧
    -- (3) Single walks on finite digraphs
    -- (3a) tail sufficiency
    ((∀ (V : Type*) [Fintype V] (E : V → V → Prop) (w : V → V → ℝ) (p : ℕ → V) (μ : ℝ),
        (∀ x y, E x y → 0 < w x y) → IsWalk E p →
        (∀ c : List V, IsCycle (InfOften p) c → cycleMean w c = μ) →
        Tendsto (meanWeight w p) atTop (nhds μ)) ∧
      -- (3a') sharpness, binary-density universality
      (∀ (V : Type*) [Fintype V] (E : V → V → Prop) (w : V → V → ℝ),
        IsStronglyConnected E → (∀ x y, E x y → 0 < w x y) →
        ∀ c₁ c₂ : List V, IsCycle E c₁ → IsCycle E c₂ → cycleMean w c₁ ≠ cycleMean w c₂ →
        ∃ (L : ℕ) (B : Bool → ℕ → V), 0 < L ∧
          (∀ b, B b 0 = B false 0) ∧
          (∀ b j, j + 1 < L → E (B b j) (B b (j + 1))) ∧
          (∀ b, E (B b (L - 1)) (B false 0)) ∧
          ∀ x : ℕ → Bool,
            IsWalk E (fun i => B (x (i / L)) (i % L)) ∧
            (∀ u v, E u v → InfOften (fun i => B (x (i / L)) (i % L)) u v) ∧
            (IsAperiodic (fun i => B (x (i / L)) (i % L)) ↔ IsAperiodic x) ∧
            ((∃ M : ℝ, Tendsto (meanWeight w (fun i => B (x (i / L)) (i % L))) atTop (nhds M)) ↔
              ∃ d : ℝ, Tendsto (onesDensity x) atTop (nhds d))) ∧
      -- (3a'') all positive weights at once
      (∀ (V : Type*) [Fintype V] [DecidableEq V] (E : V → V → Prop) (p : ℕ → V),
        IsWalk E p →
        ((∀ w : V → V → ℝ, (∀ x y, E x y → 0 < w x y) →
            ∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)) ↔
          ∀ u v, ∃ f : ℝ, Tendsto (fun n => empFreq p n u v) atTop (nhds f))) ∧
      -- (3a''') exact criterion for tail graphs of cyclomatic number at most 2
      (∀ (V : Type*) [Fintype V] [DecidableEq V] (E : V → V → Prop) (w : V → V → ℝ) (p : ℕ → V),
        (∀ x y, E x y → 0 < w x y) → IsWalk E p → tailBetti p ≤ 2 →
        ((∃ L : ℝ, Tendsto (meanWeight w p) atTop (nhds L)) ↔
          ((∃ μ : ℝ, ∀ c : List V, IsCycle (InfOften p) c → cycleMean w c = μ) ∨
            ∀ u v, ∃ f : ℝ, Tendsto (fun n => empFreq p n u v) atTop (nhds f)))) ∧
      -- (3b) limits of edge frequencies are probability circulations
      (∀ (V : Type*) [Fintype V] [DecidableEq V] (E : V → V → Prop) (w : V → V → ℝ)
        (p : ℕ → V) (ν : V → V → ℝ),
        (∀ x y, E x y → 0 < w x y) → IsWalk E p →
        (∀ u v, Tendsto (fun n => empFreq p n u v) atTop (nhds (ν u v))) →
        (∀ u v, 0 ≤ ν u v) ∧
        (∑ u : V, ∑ v : V, ν u v = 1) ∧
        (∀ u v, ¬ E u v → ν u v = 0) ∧
        (∀ v : V, ∑ u : V, ν u v = ∑ u : V, ν v u) ∧
        Tendsto (meanWeight w p) atTop (nhds (∑ u : V, ∑ v : V, ν u v * w u v))) ∧
      (∃ (E : Fin 2 → Fin 2 → Prop) (w : Fin 2 → Fin 2 → ℝ) (p : ℕ → Fin 2),
        IsStronglyConnected E ∧ (∀ x y, E x y → 0 < w x y) ∧
        IsWalk E p ∧ IsAperiodic p ∧
        Tendsto (meanWeight w p) atTop (nhds 1) ∧
        ∃ u v : Fin 2, ¬ ∃ f : ℝ, Tendsto (fun n => empFreq p n u v) atTop (nhds f))) ∧
    -- (4) Infinite-graph ray & transient-walk theorems (MO 418348 Answer #418423)
    ((∀ (V : Type*) (E : V → V → Prop) (w : V → V → ℝ),
        (∀ x y, E x y → 0 < w x y) →
        (∀ r : ℕ → V, IsRay E r → ∃ L : ℝ, Tendsto (meanWeight w r) atTop (nhds L)) →
        ∀ (r₁ r₂ : ℕ → V) (L₁ L₂ : ℝ),
          IsRay E r₁ → IsRay E r₂ → DirectedHalinEquiv E r₁ r₂ →
          Tendsto (meanWeight w r₁) atTop (nhds L₁) →
          Tendsto (meanWeight w r₂) atTop (nhds L₂) →
          L₁ = L₂) ∧
      (∀ (V : Type*) (E : V → V → Prop) (w : V → V → ℝ) (p : ℕ → V) (L : ℝ),
        IsWalk E p →
        Tendsto (fun i : ℕ => w (p i) (p (i + 1))) atTop (nhds L) →
        Tendsto (meanWeight w p) atTop (nhds L)) ∧
      (∃ w₁ w₂ : ℕ → ℕ → ℝ,
        (∀ x y, y = x + 1 → 0 < w₁ x y ∧ w₁ x y ≤ 2) ∧
        (∀ x y, y = x + 1 → 0 < w₂ x y ∧ w₂ x y ≤ 2) ∧
        (∃ L : ℝ, Tendsto (meanWeight w₁ id) atTop (nhds L)) ∧
        (¬ ∃ L : ℝ, Tendsto (meanWeight w₂ id) atTop (nhds L)))) := by
  sorry

end OMA.S_mo_418348_c2
