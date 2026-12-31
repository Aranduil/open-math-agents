-- corrects: mo-427107
import Mathlib

/-!
# Graphs whose real cycle space is spanned by triangles

Source: https://mathoverflow.net/questions/427107 (asked 2022-07-22). The answer on that page by
Mutasim Mim (2025-08-29), a coauthor, points to S. M. Cioabă, K. Guo, C. Ji and M. Mim, *Clique complexes of
strongly regular graphs, their eigenvalues, and cohomology groups*, https://arxiv.org/abs/2508.05871
(August 2025), Linear Algebra Appl. (2025), https://doi.org/10.1016/j.laa.2025.10.013, Section 5,
which collects sufficient conditions for this property. Corollary 5.15 there is due to
R. Meshulam, *The clique complex and hypergraph matching*, Combinatorica 21 (2001) 89-94.
Credit: @pankajarm

What the source asks. For a finite simple graph `G`, let `Z(G)` be the real vector space spanned
by the signed edge chains of its cycles (equivalently, the antisymmetric edge functions with zero
sum at every vertex) and `Z_3(G)` the subspace spanned by its triangles. The asker studies the
graphs with `Z_3(G) = Z(G)`, notes that chordal graphs, triangular grids and wheels have it, and
asks whether such graphs are studied in the literature and what they are called.

The answer. These are the graphs whose clique complex has trivial first real homology (and so
trivial first cohomology), and they are studied in Section 5 of the paper above, which gives
sufficient graph-theoretic conditions for the property.

What is stated here, in five parts.
1. The merged statement of this problem: `Z_3(G) = Z(G)` holds exactly when the first real
   homology group of the clique complex, cycles modulo boundaries of triangles, is trivial. This
   is true by the definition of the quotient and is kept only because the merged statement has
   it; part 2 is the characterization.
2. The characterization used in the paper (Section 5 opens with it: trivial first cohomology of
   the clique complex, `im δ0 = ker δ1`; the paper passes to homology by Lim, Theorem 5.3): for
   every finite graph, `Z_3(G) = Z(G)` holds if and only if every antisymmetric edge function `g`
   whose sum `g a b + g b c + g c a` vanishes on every triangle is a gradient, `g a b = p b - p a`
   on every edge for some `p : V → ℝ`.
3. Theorem 5.14 of the paper: if every induced cycle of length at least four has four consecutive
   vertices with a common neighbour, then `Z_3(G) = Z(G)`.
4. Corollary 5.15 of the paper (Meshulam): if any four distinct vertices have a common neighbour,
   then `Z_3(G) = Z(G)`. It follows from part 3, as the paper says.
5. The asker's remark that every chordal graph (no induced cycle of length at least four) has the
   property. It also follows from part 3, whose hypothesis is then empty; the paper notes this.
The asker's further remarks (the count `|E| - |V| + 1` of independent triangles for connected
graphs, the examples of grids and wheels, and that the property does not imply chordality) and the
strongly regular graph results of the same section are not stated.

Earlier work. Comments under the question already point the same way. Dima Pasechnik
(2022-07-22) remarked that the condition concerns the complex of vertices, edges and triangles of
the graph and says that its fundamental group has trivial abelianisation (over the reals this
holds only up to torsion, so it is not stated as an equivalence here); YCC (2022-07-23) asked
whether graphs with simply connected clique complexes satisfy the condition, and the asker thought
so. No earlier Lean proof of these statements was found.

Conventions. Edge chains are functions `f : V → V → ℝ`, with `f i j` the coefficient of the
oriented edge from `i` to `j`; `cycles G` are those vanishing off edges, antisymmetric and with
zero sum at every vertex. `triangleSpan G` is spanned by the chains `(a,b) + (b,c) + (c,a)` of
triangles. An induced cycle of length `m + 4` is an injective `c : Fin (m + 4) → V` in which
`c i` and `c j` are adjacent exactly when `j = i + 1` or `i = j + 1` (indices modulo `m + 4`).
-/

namespace OMA.S_mo_427107_c2

def cycles {V : Type} [Fintype V] (G : SimpleGraph V) :
    Submodule ℝ (V → V → ℝ) where
  carrier := {f | (∀ i j, ¬ G.Adj i j → f i j = 0) ∧
    (∀ i j, f j i = -f i j) ∧ (∀ i, ∑ j, f i j = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hfskew, hfsum⟩ ⟨hg, hgskew, hgsum⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      simp [hf i j hij, hg i j hij]
    · intro i j
      simp [hfskew i j, hgskew i j, add_comm]
    · intro i
      simp [Finset.sum_add_distrib, hfsum i, hgsum i]
  smul_mem' := by
    rintro r f ⟨hf, hfskew, hfsum⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      simp [hf i j hij]
    · intro i j
      simp [hfskew i j]
    · intro i
      simp [← Finset.mul_sum, hfsum i, smul_eq_mul]

def vertexDelta {V : Type} [DecidableEq V] (a i : V) : ℝ :=
  if i = a then 1 else 0

def signedEdge {V : Type} [DecidableEq V] (a b i j : V) : ℝ :=
  vertexDelta a i * vertexDelta b j - vertexDelta b i * vertexDelta a j

def triangleBoundary {V : Type} [DecidableEq V] (a b c i j : V) : ℝ :=
  signedEdge a b i j + signedEdge b c i j + signedEdge c a i j

def triangleGenerators {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    Set (V → V → ℝ) :=
  {z | ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ z = triangleBoundary a b c}

def triangleSpan {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    Submodule ℝ (V → V → ℝ) :=
  Submodule.span ℝ (triangleGenerators G)

def cliqueH1 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :=
  (cycles G) ⧸ (triangleSpan G).comap (cycles G).subtype

/-- `c` is an induced cycle of length `m + 4` in `G`. -/
def IsInducedCycle {V : Type} (G : SimpleGraph V) {m : ℕ} (c : Fin (m + 4) → V) : Prop :=
  Function.Injective c ∧ ∀ i j, G.Adj (c i) (c j) ↔ (j = i + 1 ∨ i = j + 1)

/-- Every induced cycle of length at least four has four consecutive vertices with a common
neighbour (the hypothesis of Theorem 5.14 of the paper). -/
def FourConsecutiveCondition {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ (m : ℕ) (c : Fin (m + 4) → V), IsInducedCycle G c →
    ∃ (i : Fin (m + 4)) (w : V), G.Adj w (c i) ∧ G.Adj w (c (i + 1)) ∧
      G.Adj w (c (i + 2)) ∧ G.Adj w (c (i + 3))

/-- `G` has no induced cycle of length at least four. -/
def IsChordal {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ (m : ℕ) (c : Fin (m + 4) → V), ¬ IsInducedCycle G c

theorem main :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      triangleSpan G = cycles G ↔ Subsingleton (cliqueH1 G)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      triangleSpan G = cycles G ↔
        ∀ g : V → V → ℝ, (∀ i j, g j i = -g i j) →
          (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → g a b + g b c + g c a = 0) →
          ∃ p : V → ℝ, ∀ a b, G.Adj a b → g a b = p b - p a) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      FourConsecutiveCondition G → triangleSpan G = cycles G) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ∃ w, G.Adj w a ∧ G.Adj w b ∧ G.Adj w c ∧ G.Adj w d) →
      triangleSpan G = cycles G) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      IsChordal G → triangleSpan G = cycles G) := by
  sorry

end OMA.S_mo_427107_c2
