-- corrects: arxiv-1912.06302
import Mathlib

/-!
# arXiv 1912.06302: Turán bound for coloured unavoidable patterns

Source: https://arxiv.org/abs/1912.06302 (Matt Bowen, Adriana Hansberg, Amanda Montejano and
Alp Müyesser, Colored unavoidable patterns and balanceable graphs, 13 December 2019;
Electronic J. Combin. 31(2) (2024), P2.22, doi 10.37236/10571), Conjecture 1.5.
Credit: corrected version by @pankajarm (former edition by @marcusbuffett; first proof by
@marcusbuffett, pull request 87349, shortened by @prestoncoleman96, pull request 123137).

The family (Definition 1.2 of the paper, taken from Bowen, Lamaison and Müyesser, Electronic
J. Combin. 27(4) (2020), P4.4, doi 10.37236/8184). Let k, t, r
be positive integers and let H be a complete graph on k t vertices whose edges are r-coloured.
H belongs to the family F_t^r if there is a partition of the vertices of H into k parts
V_1, ..., V_k, each of size t, such that
(1) for all i and j, H[V_i] and H[V_i x V_j] are monochromatic,
(2) all r colours are present in H,
(3) not all r colours are present in H minus V_i, for any i.
For a type W of vertices with a symmetric colouring c, Mem r t c says that the complete graph on
W coloured by c belongs to F_t^r; edges are the pairs of distinct vertices.

The question (Definition 1.4 and Conjecture 1.5). ex_r(K_n, F) is the least m such that every
r-colouring of K_n with more than m edges of each colour contains a member of F. Conjecture 1.5:
for every r at least 2 and t at least 1 there is a constant C = C(r, t) such that
ex_r(K_n, F_t^r) is at most C n^(2 - 1/t) for n large enough. Since edge counts are integers,
this says exactly that every r-colouring of K_n with more than C n^(2 - 1/t) edges of each
colour contains a member of F_t^r.

What is stated. Conjecture 1.5 as above: for all r at least 2 and t at least 1 there are a real
C greater than 0 and an N such that for every n at least N and every symmetric colouring c of
the pairs of vertices of K_n (vertex set Fin n, values in Fin r, the diagonal is never read)
with more than C n^(2 - 1/t) edges {u, v}, u less than v, of each colour, some vertex set S
induces a coloured complete graph in F_t^r. A member of F_t^r inside K_n is the complete graph
on a vertex subset with the induced colouring. The exponent is a real power. The tightness
discussion of the paper (which depends on lower bounds for ex(n, K_(t,t))) is not stated.

What changed. The former edition states Proposition 3.2 of the paper (a rainbow path with three
edges in a 3-coloured K_n, n at least 5, when every colour is used), a lemma of the paper's
Section 3 on balanced paths, while the site's text for this problem asks for the conjecture
(flagged in the night audit of 29 and 30 November and in upstream issue 121898 by @jswiergo).
This edition states the conjecture.

Earlier work. The conjecture is a theorem of António Girão and Robert Hancock, Two Ramsey
problems in blowups of graphs, arXiv 2205.12826 (May 2022; European J. Combin. 120 (2024),
103984, doi 10.1016/j.ejc.2024.103984), Theorem 2.2, proved on paper by dependent random choice
and repeated bipartite Ramsey arguments. The case r = 2 is due to Girão and Narayanan (Math.
Proc. Cambridge Philos. Soc. 172 (2022), 423-442, doi 10.1017/S030500412100027X), as the
source says. The paper itself proves the weaker bound with exponent 2 - 1/(t r^(r-1)) in
Theorem 1.6 (the abstract says 2 - 1/(t r^r)). Only the Lean proof is claimed here.

Method. The Lean proof follows Girão and Hancock's proof of Theorem 2.2: dependent random
choice for each colour, repeated Ramsey cleaning from colour r down to colour 1, a blowup with
2r parts, and a minimal set of parts that still shows every colour. The dependent random
choice lemma is Fox and Sudakov's; it is proved here by counting t-tuples. What differs: each
D_j is picked among many t-sets so that its common neighbourhood avoids the parts already
built, where the paper has all these sets disjoint from the start.
-/

namespace OMA.S_arxiv_1912_06302_c2

/-- Definition 1.2: the complete graph on `W`, edge-coloured by `c`, belongs to `F_t^r`. -/
def Mem (r t : ℕ) {W : Type} (c : W → W → Fin r) : Prop :=
  ∃ k : ℕ, ∃ P : Fin k → Finset W,
    (∀ i, (P i).card = t) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    (∀ w, ∃ i, w ∈ P i) ∧
    (∀ i j, ∃ col : Fin r, ∀ u ∈ P i, ∀ v ∈ P j, u ≠ v → c u v = col) ∧
    (∀ col : Fin r, ∃ u v, u ≠ v ∧ c u v = col) ∧
    (∀ i, ∃ col : Fin r, ∀ u v, u ∉ P i → v ∉ P i → u ≠ v → c u v ≠ col)

/-- The number of edges `{u, v}` of colour `col` in the colouring `c` of `K_n`. -/
def edgeCount {n r : ℕ} (c : Fin n → Fin n → Fin r) (col : Fin r) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ c p.1 p.2 = col)).card

theorem main : ∀ r t : ℕ, 2 ≤ r → 1 ≤ t →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ c : Fin n → Fin n → Fin r, (∀ u v, c u v = c v u) →
        (∀ col : Fin r, C * (n : ℝ) ^ ((2 : ℝ) - 1 / (t : ℝ)) < (edgeCount c col : ℝ)) →
        ∃ S : Finset (Fin n), Mem r t (fun a b : S => c a b) := by
  sorry

end OMA.S_arxiv_1912_06302_c2
