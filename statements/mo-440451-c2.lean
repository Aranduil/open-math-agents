-- corrects: mo-440451
import Mathlib

/-!
# Uniform polynomial growth and separated, edge-contracting Euclidean maps

Source: https://mathoverflow.net/questions/440451 (Anton Petrunin, 2023-02-08).
Credit: corrected version by @pankajarm (former edition by @DanielZagaynov).

The former edition embeds the integer path in the real line by the identity. It leaves
open the sufficiency of polynomial growth for a general connected infinite graph.

Problem text shown on lefttosolve.com for mo-440451, word for word:

Let $\Gamma$ be a connected infinite graph with polynomial growth. Must there be a map $v\mapsto\tilde v$ from its vertex set to some Euclidean space $\mathbb R^N$ satisfying (a) and (b)?

- (a) there is $\varepsilon>0$ such that $|\tilde v-\tilde w|>\varepsilon$ for all vertices $v\neq w$;
- (b) $|\tilde v-\tilde w|\le1$ for every pair of adjacent vertices $v,w$.

**Definitions**
- *Polynomial growth*: there is a polynomial $P$ such that $|B_R(v)|\le P(R)$ for every vertex $v$ and every $R$, where $|B_R(v)|$ is the number of vertices at graph distance at most $R$ from $v$.
- The dimension $N$ is finite and may depend on $\Gamma$.

**What counts as a solution**: a proof that polynomial growth is sufficient, or a graph of polynomial growth with no such map.

**Known**
- Polynomial growth is necessary: if a map with (a) and (b) exists, such a polynomial $P$ exists.
- The conditions are much weaker than a bi-Lipschitz embedding.
- A postscript to the question says that it is answered in R. Krauthgamer and J. Lee, "The intrinsic dimensionality of graphs", *Combinatorica* 27(5), 2007.

Stated here: For every connected graph on an infinite vertex type, a map into some
`EuclideanSpace ℝ (Fin D)` with the two distance properties above exists if and only
if there are natural numbers C and k with |B_R(v)| ≤ C (R + 1)^k for every vertex v
and natural radius R. The balls are closed balls of the path metric `SimpleGraph.dist`.
Their finiteness is explicit because `Set.ncard` is zero for infinite sets. A polynomial
bound gives such C and k by bounding its coefficients and taking its degree. The
converse uses the polynomial C (R + 1)^k. Real radii reduce to natural radii by
taking their floor. The theorem includes the necessity direction.

Not stated here: the optimal dimension bound, since the question asks only for some
finite dimension.

Earlier work.
R. Krauthgamer and J. R. Lee, The intrinsic dimensionality of graphs, Combinatorica
27 (2007), no. 5, 551–585, Theorems 4.2 and 5.5, give the finite graph result and
the scheme of relative embeddings on nested partitions. Section 6 gives the Euclidean
form. The reference was supplied on 2023-02-08 by the commenter now shown as user1079.
The question has no posted answer. Moishe Kohan suggested the Heisenberg group as a
test case. Alexandre Eremenko discussed finite dimension in the comments.

This proof uses growing regions (Awerbuch 1985, Linial and Saks 1993) in place of
the random partitions and Local Lemma in Theorem 5.3. Each layer controls the loss
inside every ball. The proof adds the passage to infinite graphs by compactness.

@Genbox proposed the integer path statement in PR #150066 on 2026-11-30, merged
in batch #174713 on 2026-12-03. The proofs in PRs #185692 by @yongukpark, #186731
by @rongou and #186865 by @asieke (all submitted 2026-12-03), and #203133 by
@DanielZagaynov (2026-12-06) address the integer path. Toolbloxindex's December
2026 note, DOI 10.5281/zenodo.24803348, treats that same case. @CydeWeys flagged
the missing general claim in issue #190248 on 2026-12-04. @jswiergo (2026-12-04),
@sassmama27 (2026-12-08) and @nlhoahiep (2026-12-23) confirmed it.

The mathematical result is Krauthgamer and Lee's. Only this Lean statement and its
Lean proof are claimed here.
-/

namespace OMA.S_mo_440451_c2

universe u

open SimpleGraph

/-- Uniform polynomial growth: the closed ball of radius `R` about any vertex is finite and has
at most `C * (R + 1) ^ k` vertices. -/
def PolynomialGrowth {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ C k : ℕ, ∀ (v : V) (R : ℕ),
    {w | G.dist v w ≤ R}.Finite ∧ {w | G.dist v w ≤ R}.ncard ≤ C * (R + 1) ^ k

/-- The map asked for in the question: into a finite-dimensional Euclidean space, more than `ε`
apart on distinct vertices, at most `1` apart on adjacent vertices. -/
def SeparatedEdgeContraction {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (D : ℕ) (f : V → EuclideanSpace ℝ (Fin D)) (ε : ℝ), 0 < ε ∧
    (∀ v w : V, v ≠ w → ε < dist (f v) (f w)) ∧
    (∀ v w : V, G.Adj v w → dist (f v) (f w) ≤ 1)

theorem main : ∀ {V : Type u} (G : SimpleGraph V), G.Connected → Infinite V →
    (SeparatedEdgeContraction G ↔ PolynomialGrowth G) := by
  sorry

end OMA.S_mo_440451_c2

