-- corrects: mo-369168
import Mathlib

/-!
# Counterexamples to Nash-Williams's 1975 digraph Hamiltonicity conjecture (Q1 and Q2)

Source: https://mathoverflow.net/questions/369168
Parent: statements/mo-369168.lean (submitted by @xor2k).

The question (joro, MathOverflow 369168) lists three 6-vertex digraphs `g1`, `g2`, `g3`
and asks:
* Q1: Are these counterexamples to Nash-Williams's 1975 degree-sequence conjecture for
  Hamiltonian digraphs (as restated in MathOverflow 124217)?
* Q2: Can we get infinitely many counterexamples from the small ones?

The parent statement `mo-369168` (flagged on 2026-12-15) formalized only Q1, leaving Q2
unstated. This corrected edition states both Q1 and the existence of a loopless
counterexample digraph of every order `n ≥ 6` (in particular, infinitely many
counterexamples). The planarity remark in the question is not stated, and because Q2 does
not prescribe a formal derivation operation from `g1`, `g2`, `g3`, Q2 is formalized as
the existence of counterexamples of every order `n ≥ 6`.

As noted on MathOverflow 124217 and 369168 (comments by Louis D and joro), `g1` is
isomorphic to the 2013 counterexample from MathOverflow 124217 and `g3` is obtained from
`g2` by deleting the arc `(5, 4)`. For `n = 7` and `n ≥ 8`, the accompanying proof uses
the explicit 7-vertex digraph `G_7` and the infinite family `F_{n - 4}` (consisting of a
4-vertex gadget joined to a complete bidirected clique of size `n - 4`) described by
Peter Graham at https://hexagonmath.org/2611.00844v1.

Conventions:
* A simple loopless digraph on `{0, ..., n - 1}` is represented by its arc set
  `E : Finset (Fin n × Fin n)` satisfying `∀ v, (v, v) ∉ E`; opposite arcs `(u, v)` and
  `(v, u)` are both allowed.
* `StronglyConnected E`: every vertex reaches every other vertex along directed arcs.
* `outSeq E` and `inSeq E`: the lists of out-degrees and in-degrees sorted in
  nondecreasing order via `List.insertionSort`; `dPlus E i` and `dMinus E i` are their
  1-based `i`-th entries (`d_1 ≤ ... ≤ d_n`).
* `NashWilliamsCondition E`: for every `1 ≤ i` with `2 * i < n`,
  `(i + 1 ≤ dPlus E i ∨ n - i ≤ dMinus E (n - i))` and
  `(i + 1 ≤ dMinus E i ∨ n - i ≤ dPlus E (n - i))`.
* `HasHamiltonCycle E`: there exists a bijection `f : Fin n → Fin n` such that
  `(f i, f (finRotate n i)) ∈ E` for every `i : Fin n`.

Credit: @yhay81
-/

namespace OMA.S_mo_369168_c2

/-- Every vertex can be reached from every vertex along directed arcs. -/
def StronglyConnected {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (fun a b => (a, b) ∈ E) u v

/-- The out-degree of `v`: the number of arcs leaving `v`. -/
def outDeg {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w : Fin n => (v, w) ∈ E).card

/-- The in-degree of `v`: the number of arcs entering `v`. -/
def inDeg {n : ℕ} (E : Finset (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun w : Fin n => (w, v) ∈ E).card

/-- The out-degrees of all vertices in nondecreasing order. -/
def outSeq {n : ℕ} (E : Finset (Fin n × Fin n)) : List ℕ :=
  List.insertionSort (· ≤ ·) ((List.finRange n).map (outDeg E))

/-- The in-degrees of all vertices in nondecreasing order. -/
def inSeq {n : ℕ} (E : Finset (Fin n × Fin n)) : List ℕ :=
  List.insertionSort (· ≤ ·) ((List.finRange n).map (inDeg E))

/-- `d_i^+` for `1 ≤ i ≤ n`: the `i`-th smallest out-degree. -/
def dPlus {n : ℕ} (E : Finset (Fin n × Fin n)) (i : ℕ) : ℕ := (outSeq E).getD (i - 1) 0

/-- `d_i^-` for `1 ≤ i ≤ n`: the `i`-th smallest in-degree. -/
def dMinus {n : ℕ} (E : Finset (Fin n × Fin n)) (i : ℕ) : ℕ := (inSeq E).getD (i - 1) 0

/-- The degree sequence condition of Nash-Williams's 1975 conjecture: for all `1 ≤ i < n/2`,
(i) `d_i^+ ≥ i + 1` or `d_{n-i}^- ≥ n - i`, and (ii) `d_i^- ≥ i + 1` or `d_{n-i}^+ ≥ n - i`. -/
def NashWilliamsCondition {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ i : ℕ, 1 ≤ i → 2 * i < n →
    (i + 1 ≤ dPlus E i ∨ n - i ≤ dMinus E (n - i)) ∧
    (i + 1 ≤ dMinus E i ∨ n - i ≤ dPlus E (n - i))

/-- The digraph has a directed Hamilton cycle `f 0 → f 1 → ... → f (n-1) → f 0`. -/
def HasHamiltonCycle {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ f : Fin n → Fin n, Function.Bijective f ∧ ∀ i : Fin n, (f i, f (finRotate n i)) ∈ E

/-- A loopless counterexample to Nash-Williams's 1975 conjecture. -/
def IsCounterexample {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  3 ≤ n ∧ (∀ v : Fin n, (v, v) ∉ E) ∧ StronglyConnected E ∧
    NashWilliamsCondition E ∧ ¬ HasHamiltonCycle E

/-- The digraph `g1` listed in MathOverflow 369168. -/
def g1 : Finset (Fin 6 × Fin 6) :=
  {(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5), (3, 0), (3, 1), (3, 4), (3, 5), (4, 1),
   (4, 2), (4, 3), (4, 5), (5, 0), (5, 2), (5, 3), (5, 4)}

/-- The digraph `g2` listed in MathOverflow 369168. -/
def g2 : Finset (Fin 6 × Fin 6) :=
  {(0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (2, 0), (2, 4), (3, 0), (3, 1), (3, 4),
   (3, 5), (4, 0), (4, 3), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4)}

/-- The digraph `g3` listed in MathOverflow 369168. -/
def g3 : Finset (Fin 6 × Fin 6) :=
  {(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 0), (2, 1), (2, 4), (2, 5), (3, 1),
   (3, 5), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2), (5, 3)}

/-- Q1 and Q2: `g1`, `g2`, `g3` are counterexamples to Nash-Williams's 1975 conjecture,
and counterexamples exist for every order `n ≥ 6` (hence infinitely many). -/
theorem main :
    IsCounterexample g1 ∧ IsCounterexample g2 ∧ IsCounterexample g3 ∧
      ∀ n : ℕ, 6 ≤ n → ∃ E : Finset (Fin n × Fin n), IsCounterexample E := by
  sorry

end OMA.S_mo_369168_c2
