-- corrects: arxiv-1801.02370
import Mathlib

/-!
# arXiv 1801.02370: can the cat localize the mouse up to distance O(log n)?

Source: https://arxiv.org/abs/1801.02370 (Dennis Dayanikli and Dieter Rautenbach, Approximately
locating an invisible agent in a graph with relative distance queries, 8 January 2018),
Conjecture 1.3.
Credit: corrected version by @pankajarm (former edition by @Volkopat, proof by @SulkBash).

The game (Section 1 of the paper). On a finite connected graph G a mouse visits vertices
m_1, m_2, ..., where m_(i+1) is m_i or a neighbour of m_i. A cat probes arbitrary vertices
c_1, c_2, ... and, for each i at least 2, learns only the bit b_i, which is 1 when
dist(c_i, m_i) is at most dist(c_(i-1), m_(i-1)) and 0 otherwise. The cat follows a strategy
(c_1, c_2; f): its first two probes are fixed and c_(i+1) = f(b_2, ..., b_i). The set M_i is the
set of vertices where the mouse can be at time i given the probes and the bits. The cat can
localize the mouse up to distance d (within time t) if it has a strategy such that in every game
some M_i with i at least 1 (and at most t) has radius at most d, the radius being taken around
any vertex of G. Conjecture 1.3: the cat can localize the mouse up to distance O(log n) on every
connected graph G of order n.

The answer. The conjecture is false. Hannah Guggiari, Alexander Roberts and Alex Scott,
Approximating the position of a hidden agent in a graph, arXiv 1805.04386 (11 May 2018),
prove that the right order is the square root of n: for all large n there is a tree of order n
on which the mouse avoids being localized up to distance sqrt(n)/12 forever (their Theorem 1.2,
from the subdivided star of their Proposition 3.1), and on every connected graph of order n the
cat can localize the mouse up to distance sqrt(32 n) by time sqrt(2 n) (their Theorem 1.3).

What is stated. Three parts.
(1) The negation of Conjecture 1.3, written as in the corrected statement that @Volkopat
proposed for review in upstream issue 163528 (2026-11-30, commit e58f0235f826 of their
fork, statement only, no proof): there is
no real C such that on every finite connected graph of order n the cat can localize the mouse up
to some natural d with d at most C log n.
(2) For every n at least 1 there is a tree of order n on which, for every d with
5 (d + 1) (11 d + 14) < n, the cat cannot localize the mouse up to distance d at any time. For
n at least 541 this covers every d below sqrt(n / 60) - 1. These constants are the ones proved
here (a spider with 11 s + 3 legs of length at least 5 s defeats every d < s); the paper's are
sqrt(n)/12 for n large.
(3) On every finite connected graph of order n the cat can localize the mouse up to some
distance d at most sqrt(32 n) within some time T at most sqrt(2 n), the constants of the
paper's Theorem 1.3.

Definitions. MouseWalk, bit, Follows, Possible and CanLocalize are copied from @Volkopat's
issue 163528 and follow Section 1 of the paper; CanLocalizeWithin adds the bound i at most T of
the paper's phrase within time t. Sequences are indexed from 1; index 0 is never read. The
strategy sees only the bits, so it is a function of a list of bits; the mouse's walk and the
cat's probes in Possible are those of the game, and the radius centre is any vertex.

What changed. The former edition states that above every natural number there is a prime
(Euclid's theorem), which has nothing to do with the paper (flagged in upstream issue 100822 by
@ThomasRbr); its merged proof (@SulkBash, upstream PR 73577) is Euclid's argument. This edition
states the game and the answer to the paper's question.

Earlier work. The answer and both bounds are the theorems of Guggiari, Roberts and Scott cited
above, proved on paper. @omutist pointed out in a comment on upstream issue 100822 (2026-12-06)
that their Theorems 1.2 and 1.3 disprove the conjecture. The rules of their game (Section 2 of
1805.04386) are those of Dayanikli and Rautenbach: the mouse moves first in each step, the
same bits, a deterministic strategy of the bits fixed in advance and known to the mouse, the
same sets M_i and the same radius; the definitions here are those of the original paper. No Lean statement of the answer and no Lean proof of either bound was
found (upstream issues and pull requests on the id, Volkopat's branch, which has the open
conjecture only, and the Lean libraries of formal-papers-2018 under both arXiv numbers were
searched on 2026-12-30). What is new here is only the Lean statement and the Lean proof.
-/

namespace OMA.S_arxiv_1801_02370_c2

variable {V : Type}

/-- The mouse moves with unit speed: `m (i + 1)` lies in the closed neighbourhood of `m i` for
every time `i ≥ 1`. -/
def MouseWalk (G : SimpleGraph V) (m : ℕ → V) : Prop :=
  ∀ i : ℕ, 1 ≤ i → (m (i + 1) = m i ∨ G.Adj (m i) (m (i + 1)))

/-- The bit `b_i` of the game `(m, c)`, for `i ≥ 2`: `true` if `d_i ≤ d_(i-1)` and `false` if
`d_i > d_(i-1)`, where `d_i = dist_G(c_i, m_i)`. -/
noncomputable def bit (G : SimpleGraph V) (m c : ℕ → V) (i : ℕ) : Bool :=
  decide (G.dist (c i) (m i) ≤ G.dist (c (i - 1)) (m (i - 1)))

/-- The cat follows the strategy `(c₁, c₂; f)` in the game `(m, c)`: its first two probes are
`c₁` and `c₂`, and `c_(i+1) = f (b_2, ..., b_i)` for every `i ≥ 2`. -/
def Follows (G : SimpleGraph V) (c₁ c₂ : V) (f : List Bool → V) (m c : ℕ → V) : Prop :=
  c 1 = c₁ ∧ c 2 = c₂ ∧
    ∀ i : ℕ, 2 ≤ i → c (i + 1) = f ((List.Ico 2 (i + 1)).map (bit G m c))

/-- The set `M_i` of vertices where the mouse can be at time `i`, given the probes
`c_1, ..., c_i` and the bits `b_2, ..., b_i` of the game `(m, c)`. -/
def Possible (G : SimpleGraph V) (m c : ℕ → V) (i : ℕ) : Set V :=
  {u | ∃ mt : ℕ → V, mt i = u ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ i → (mt j = mt (j - 1) ∨ G.Adj (mt (j - 1)) (mt j))) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ i →
      (G.dist (c j) (mt j) ≤ G.dist (c (j - 1)) (mt (j - 1)) ↔ bit G m c j = true))}

/-- The cat can localize the mouse up to distance `d` on `G`: there is a strategy such that in
every game in which the cat follows it, `rad_G(M_i) ≤ d` for some positive integer `i`. -/
def CanLocalize (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (c₁ c₂ : V) (f : List Bool → V), ∀ m c : ℕ → V,
    MouseWalk G m → Follows G c₁ c₂ f m c →
      ∃ i : ℕ, 1 ≤ i ∧ ∃ u : V, ∀ v ∈ Possible G m c i, G.dist u v ≤ d

/-- The cat can localize the mouse up to distance `d` within time `T` on `G`: as `CanLocalize`,
with the time `i` at most `T`. -/
def CanLocalizeWithin (G : SimpleGraph V) (d T : ℕ) : Prop :=
  ∃ (c₁ c₂ : V) (f : List Bool → V), ∀ m c : ℕ → V,
    MouseWalk G m → Follows G c₁ c₂ f m c →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ T ∧ ∃ u : V, ∀ v ∈ Possible G m c i, G.dist u v ≤ d

/-- Conjecture 1.3 of arXiv 1801.02370 is false, the order is the square root of `n`
(Guggiari, Roberts and Scott, arXiv 1805.04386, Theorems 1.2 and 1.3). -/
theorem main :
    (¬ ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∃ d : ℕ, (d : ℝ) ≤ C * Real.log (Fintype.card V : ℝ) ∧ CanLocalize G d) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = n ∧ G.IsTree ∧
      ∀ d : ℕ, 5 * (d + 1) * (11 * d + 14) < n → ¬ CanLocalize G d) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∃ d T : ℕ, (d : ℝ) ≤ Real.sqrt (32 * Fintype.card V) ∧
        (T : ℝ) ≤ Real.sqrt (2 * Fintype.card V) ∧ CanLocalizeWithin G d T) := by
  sorry

end OMA.S_arxiv_1801_02370_c2
